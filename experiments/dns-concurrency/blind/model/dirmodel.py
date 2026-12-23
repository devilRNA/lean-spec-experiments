#!/usr/bin/env python3
"""Finite directory model and explicit-state checker.

Plans are numbered 0..N. Each entry holds a plan version or NONE.
By default, finishing updates the global marker with max(marker, v).
An entry write is atomic. Cleanup is either a batch or one plan at a time.
See docs/dns-concurrency-experiment.md for the alternative interpretations.
"""
from collections import deque

NONE = -1
IDLE, APPLY, READY, CLEAN, DELP, CRASHED = 'I', 'A', 'R', 'C', 'D', 'X'

KNOWN_FIX = {
    'recheck_nonatomic',      # F1 写前再查一次版本（与写分开的两步）
    'txn_marker_check',       # F2 写事务内检查 v > 已应用标记（原子，但参照物是「完成标记」）
    'cas',                    # F4 入口级条件写：只有 v 比该入口现有记录版本新才写，否则跳过
    'spare_served',           # F5 清理时不删除仍在对外生效的记录（与删除在同一原子步内判断）
    'spare_served_nonatomic', # F5b 同上但「检查是否被引用」与「删除」是两步
    'mutex',                  # F6 全局互斥锁（无租约）：同一时刻只有一个执行器在执行+清理
    'lease',                  # F7 带租约的锁：租约可随时过期，原持有者不知情（无 fencing）
    'fence',                  # F9 开始时原子登记 claim:=v，写事务内要求 v >= claim（fencing token）
    'txn_stale_guard',        # F10 写事务内检查「我的方案还不算显著陈旧」 v > 最新版本 - G
    'pin',                    # F11 选取时原子 pin 住方案，完成时释放；清理跳过被 pin 的方案及其记录
    'bounded_lag',            # F12 环境时序假设：执行中的方案落后最新版本始终 < G（题目并未给出此保证）
}
KNOWN_IMPL = {
    'give_up',                # 实现变体：入口写事务失败（重试放弃）时跳过该入口继续，最后照常「完成」
}


class Cfg:
    def __init__(self, name, E=2, X=2, N=3, G=2, pick='latest', marker='max',
                 cleanup_ref='own', cleanup_scope='plan', cleanup_gran='atomic',
                 crash=0, fix=(), impl=()):
        self.name = name
        self.E, self.X, self.N, self.G = E, X, N, G
        assert pick in ('latest', 'any')
        assert marker in ('max', 'blind', 'derived')
        assert cleanup_ref in ('own', 'latest')
        assert cleanup_scope in ('plan', 'record')
        assert cleanup_gran in ('atomic', 'per_plan')
        self.pick, self.marker = pick, marker
        self.cleanup_ref, self.cleanup_scope, self.cleanup_gran = cleanup_ref, cleanup_scope, cleanup_gran
        self.crash = crash
        self.fix = frozenset(fix)
        self.impl = frozenset(impl)
        assert self.fix <= KNOWN_FIX, self.fix - KNOWN_FIX
        assert self.impl <= KNOWN_IMPL, self.impl - KNOWN_IMPL
        if 'spare_served_nonatomic' in self.fix:
            assert cleanup_gran == 'per_plan', 'F5b needs per_plan cleanup'
        self.uses_lock = bool({'mutex', 'lease'} & self.fix)

    def describe(self):
        d = dict(E=self.E, X=self.X, N=self.N, G=self.G, pick=self.pick, marker=self.marker,
                 cleanup_ref=self.cleanup_ref, cleanup_scope=self.cleanup_scope,
                 cleanup_gran=self.cleanup_gran, crash=self.crash,
                 fix=sorted(self.fix), impl=sorted(self.impl))
        return d


# ---------------------------------------------------------------- state helpers
# state = (gen, store, marker, claim, lock, recs, ens)
#   gen    : 最新已生成的方案版本
#   store  : 方案库中仍存在的版本（bitmask）
#   marker : 已应用标记
#   claim  : fencing 用的已登记版本（只有 F9 用）
#   lock   : 锁持有者（只有 F6/F7 用），-1 = 无
#   recs   : 每个入口当前生效记录的版本，NONE = 空
#   ens    : 每个执行器 (phase, v, k)

def versions(store):
    out, v = [], 0
    while store >> v:
        if (store >> v) & 1:
            out.append(v)
        v += 1
    return out


def fmt_v(r):
    return '∅' if r == NONE else f'v{r}'


def applied(cfg, marker, recs):
    if cfg.marker == 'derived':
        tags = [r for r in recs if r != NONE]
        return max(tags) if tags else NONE
    return marker


def set_en(ens, i, val):
    l = list(ens)
    l[i] = val
    return tuple(l)


def initial(cfg):
    return (0, 1, 0, 0, -1, (0,) * cfg.E, ((IDLE, 0, 0),) * cfg.X)


def pinned(ens):
    return {v for (ph, v, k) in ens if ph in (APPLY, READY)}


def fmt_state(cfg, s):
    gen, store, marker, claim, lock, recs, ens = s
    parts = [f'gen=v{gen}', 'store={' + ','.join(f'v{v}' for v in versions(store)) + '}']
    if cfg.marker != 'derived':
        parts.append(f'marker=v{marker}')
    if 'fence' in cfg.fix:
        parts.append(f'claim=v{claim}')
    if cfg.uses_lock:
        parts.append(f'lock={"-" if lock < 0 else "E%d" % lock}')
    parts.append('dir=[' + ', '.join(f'e{e}:{fmt_v(r)}' for e, r in enumerate(recs)) + ']')
    en = []
    for i, (ph, v, k) in enumerate(ens):
        if ph == IDLE:
            en.append(f'E{i}:idle')
        elif ph == APPLY:
            en.append(f'E{i}:apply(v{v},next=e{k})' if k < cfg.E else f'E{i}:apply(v{v},written)')
        elif ph == READY:
            en.append(f'E{i}:recheck-ok(v{v},e{k})')
        elif ph == CLEAN:
            en.append(f'E{i}:cleanup(v{v})')
        elif ph == DELP:
            en.append(f'E{i}:will-delete(v{k})')
        else:
            en.append(f'E{i}:crashed')
    parts.append(' '.join(en))
    return ' '.join(parts)


# ---------------------------------------------------------------- transitions
def _abort(cfg, s, i, why):
    gen, store, marker, claim, lock, recs, ens = s
    lock2 = -1 if lock == i else lock
    return (f'E{i} {why} → 放弃本方案', 'abort', i,
            (gen, store, marker, claim, lock2, recs, set_en(ens, i, (IDLE, 0, 0))))


def _write_steps(cfg, s, i, v, k):
    gen, store, marker, claim, lock, recs, ens = s
    out = []
    ap = applied(cfg, marker, recs)
    nxt = set_en(ens, i, (APPLY, v, k + 1))
    if 'txn_marker_check' in cfg.fix and not (v > ap):
        return [_abort(cfg, s, i, f'写 e{k} 的事务内检查 v{v} > 已应用 {fmt_v(ap)} ✗')]
    if 'fence' in cfg.fix and v < claim:
        return [_abort(cfg, s, i, f'写 e{k} 的事务内检查 v{v} ≥ claim v{claim} ✗')]
    if 'txn_stale_guard' in cfg.fix and not (v > gen - cfg.G):
        return [_abort(cfg, s, i, f'写 e{k} 的事务内检查 v{v} > 最新v{gen}-G ✗')]
    if 'cas' in cfg.fix and recs[k] != NONE and v <= recs[k]:
        out.append((f'E{i} 条件写 e{k}: v{v} ≤ 现有 {fmt_v(recs[k])} → 跳过', 'skip', i,
                    (gen, store, marker, claim, lock, recs, nxt)))
    else:
        recs2 = list(recs)
        recs2[k] = v
        tag = '条件写' if 'cas' in cfg.fix else '写'
        out.append((f'E{i} {tag} e{k} := v{v}（覆盖 {fmt_v(recs[k])}）', 'write', i,
                    (gen, store, marker, claim, lock, tuple(recs2), nxt)))
    if 'give_up' in cfg.impl:
        out.append((f'E{i} 写 e{k} 的事务多次重试失败，跳过该入口继续', 'skip', i,
                    (gen, store, marker, claim, lock, recs, nxt)))
    return out


def _delete(cfg, store, recs, plans, thr, spare_ens=None, final_record_sweep=False):
    """删除方案集合 plans 及其关联的目录记录。返回 (store2, recs2, deleted_entries)."""
    store2 = store
    for p in plans:
        store2 &= ~(1 << p)
    recs2 = list(recs)
    gone = []
    if 'spare_served' in cfg.fix:
        return store2, tuple(recs2), gone
    pins = pinned(spare_ens) if ('pin' in cfg.fix and spare_ens is not None) else set()
    for e, r in enumerate(recs):
        if r == NONE or r in pins:
            continue
        hit = r in plans
        if cfg.cleanup_scope == 'record' and (cfg.cleanup_gran == 'atomic' or final_record_sweep):
            hit = hit or r <= thr
        if hit:
            recs2[e] = NONE
            gone.append(e)
    return store2, tuple(recs2), gone


def successors(cfg, s):
    gen, store, marker, claim, lock, recs, ens = s
    out = []
    # ---- 方案生成器
    lag_ok = True
    if 'bounded_lag' in cfg.fix:
        inflight = [v for (ph, v, k) in ens if ph in (APPLY, READY)]
        lag_ok = not inflight or (gen + 1) - min(inflight) < cfg.G
    if gen < cfg.N and lag_ok:
        out.append((f'Planner 生成 v{gen + 1}', 'gen', -1,
                    (gen + 1, store | (1 << (gen + 1)), marker, claim, lock, recs, ens)))
    # ---- 环境：锁租约过期
    if 'lease' in cfg.fix and lock != -1:
        out.append((f'E{lock} 的锁租约过期（E{lock} 不知情）', 'expire', -1,
                    (gen, store, marker, claim, -1, recs, ens)))
    ncrashed = sum(1 for e in ens if e[0] == CRASHED)
    for i, (ph, v, k) in enumerate(ens):
        if ph == CRASHED:
            continue
        # ---- 环境：执行器崩溃停止
        if ncrashed < cfg.crash:
            out.append((f'E{i} 崩溃', 'crash', i,
                        (gen, store, marker, claim, lock, recs, set_en(ens, i, (CRASHED, 0, 0)))))
        if ph == IDLE:
            if cfg.uses_lock and lock != -1:
                continue
            ap = applied(cfg, marker, recs)
            vs = versions(store)
            cands = [max(vs)] if cfg.pick == 'latest' else vs
            for p in cands:
                if not p > ap:
                    continue
                if 'fence' in cfg.fix and p < claim:
                    continue
                claim2 = max(claim, p) if 'fence' in cfg.fix else claim
                lock2 = i if cfg.uses_lock else lock
                out.append((f'E{i} 选取 v{p}（开始时检查 v{p} > 已应用 {fmt_v(ap)} ✓）', 'pick', i,
                            (gen, store, marker, claim2, lock2, recs, set_en(ens, i, (APPLY, p, 0)))))
        elif ph == APPLY:
            if k < cfg.E:
                if 'recheck_nonatomic' in cfg.fix:
                    ap = applied(cfg, marker, recs)
                    if v > ap:
                        out.append((f'E{i} 写 e{k} 前复查 v{v} > 已应用 {fmt_v(ap)} ✓', 'recheck', i,
                                    (gen, store, marker, claim, lock, recs, set_en(ens, i, (READY, v, k)))))
                    else:
                        out.append(_abort(cfg, s, i, f'写 e{k} 前复查 v{v} > 已应用 {fmt_v(ap)} ✗'))
                else:
                    out.extend(_write_steps(cfg, s, i, v, k))
            else:
                if cfg.marker == 'max':
                    m2 = max(marker, v)
                elif cfg.marker == 'blind':
                    m2 = v
                else:
                    m2 = marker
                lab = f'E{i} 完成 v{v}' + ('' if cfg.marker == 'derived' else f'，已应用标记 v{marker}→v{m2}')
                out.append((lab, 'finish', i,
                            (gen, store, m2, claim, lock, recs, set_en(ens, i, (CLEAN, v, 0)))))
        elif ph == READY:
            out.extend(_write_steps(cfg, s, i, v, k))
        elif ph == CLEAN:
            thr = (v if cfg.cleanup_ref == 'own' else gen) - cfg.G
            vs = versions(store)
            pins = pinned(ens) if 'pin' in cfg.fix else set()
            lock2 = -1 if lock == i else lock
            if cfg.cleanup_gran == 'atomic':
                stale = [p for p in vs if p <= thr and p not in pins]
                store2, recs2, gone = _delete(cfg, store, recs, stale, thr, spare_ens=ens)
                thr_s = f'阈值 ≤v{thr}' if thr >= 0 else '阈值<v0'
                lab = (f'E{i} 清理（{thr_s}）：删方案 ' + ('{' + ','.join(f'v{p}' for p in stale) + '}')
                       + ('，删入口记录 ' + ','.join(f'e{e}' for e in gone) if gone else '，无入口记录被删'))
                out.append((lab, 'clean', i,
                            (gen, store2, marker, claim, lock2, recs2, set_en(ens, i, (IDLE, 0, 0)))))
            else:
                cands = [p for p in vs if k <= p <= thr and p not in pins]
                if not cands:
                    store2, recs2, gone = _delete(cfg, store, recs, [], thr, spare_ens=ens,
                                                  final_record_sweep=True)
                    lab = f'E{i} 清理结束' + ('，按版本阈值删入口记录 ' + ','.join(f'e{e}' for e in gone) if gone else '')
                    out.append((lab, 'clean', i,
                                (gen, store2, marker, claim, lock2, recs2, set_en(ens, i, (IDLE, 0, 0)))))
                else:
                    p = min(cands)
                    if 'spare_served_nonatomic' in cfg.fix:
                        if any(r == p for r in recs):
                            out.append((f'E{i} 清理检查 v{p}：仍被入口引用 → 保留', 'clean', i,
                                        (gen, store, marker, claim, lock, recs, set_en(ens, i, (CLEAN, v, p + 1)))))
                        else:
                            out.append((f'E{i} 清理检查 v{p}：无入口引用 → 准备删除', 'clean', i,
                                        (gen, store, marker, claim, lock, recs, set_en(ens, i, (DELP, v, p)))))
                    else:
                        store2, recs2, gone = _delete(cfg, store, recs, [p], thr, spare_ens=ens)
                        lab = f'E{i} 清理 v{p}' + ('，删入口记录 ' + ','.join(f'e{e}' for e in gone) if gone else '')
                        out.append((lab, 'clean', i,
                                    (gen, store2, marker, claim, lock, recs2, set_en(ens, i, (CLEAN, v, p + 1)))))
        elif ph == DELP:
            p = k
            store2 = store & ~(1 << p)
            recs2 = list(recs)
            gone = []
            for e, r in enumerate(recs):
                if r == p:
                    recs2[e] = NONE
                    gone.append(e)
            lab = f'E{i} 删除方案 v{p} 及其记录' + ('，删入口记录 ' + ','.join(f'e{e}' for e in gone) if gone else '')
            out.append((lab, 'clean', i,
                        (gen, store2, marker, claim, lock, tuple(recs2), set_en(ens, i, (CLEAN, v, p + 1)))))
    return out


# ---------------------------------------------------------------- properties
def state_props(cfg):
    """名字 -> 判定函数(state) -> bool（True = 满足）。"""
    has_marker = cfg.marker != 'derived'
    P = {}
    # ---------- 初始规格（设计者自然会写的、按组件分的契约）
    P['I2_清理不删最新方案与已应用方案'] = (
        lambda s: ((s[1] >> s[0]) & 1) == 1 and (not has_marker or ((s[1] >> s[2]) & 1) == 1))
    # ---------- 业务意图规格
    P['B1_每个入口始终可查到后端'] = lambda s: all(r != NONE for r in s[5])
    if has_marker:
        P['B3_已应用标记如实_目录不落后于标记'] = lambda s: all(r != NONE and r >= s[2] for r in s[5])
    P['B4_生效记录引用的方案未被清理'] = lambda s: all(r == NONE or ((s[1] >> r) & 1) for r in s[5])
    # ---------- 不属于需求的对照性质（用来检查强规格没有过度约束）
    P['X1_所有入口同一版本(非需求)'] = lambda s: len({r for r in s[5]}) <= 1
    return P


def trans_props(cfg):
    has_marker = cfg.marker != 'derived'
    P = {}
    if has_marker:
        P['I1_已应用标记单调不减'] = lambda s, lab, kind, i, t: t[2] >= s[2]
    # 写契约：写步骤只把入口改成本执行器方案的完整记录（非空）
    def i3(s, lab, kind, i, t):
        if kind != 'write':
            return True
        changed = [e for e in range(cfg.E) if s[5][e] != t[5][e]]
        return all(t[5][e] == s[6][i][1] and t[5][e] != NONE for e in changed) and len(changed) <= 1
    P['I3_写事务原子且写入完整非空方案'] = i3
    P['I4_完成时刻各入口非空(检查点式端到端检查)'] = (
        lambda s, lab, kind, i, t: kind != 'finish' or all(r != NONE for r in t[5]))
    P['B2_入口不回退到更旧方案'] = (
        lambda s, lab, kind, i, t: all(not (a != NONE and b != NONE and b < a) for a, b in zip(s[5], t[5])))
    return P


INITIAL_SPEC = ['I1_已应用标记单调不减', 'I2_清理不删最新方案与已应用方案', 'I3_写事务原子且写入完整非空方案',
                'I4_完成时刻各入口非空(检查点式端到端检查)', 'I5_已应用标记最终能到最新版本']
INTENT_SPEC = ['B1_每个入口始终可查到后端', 'B2_入口不回退到更旧方案', 'B3_已应用标记如实_目录不落后于标记',
               'B4_生效记录引用的方案未被清理', 'B5_最新方案最终在所有入口生效', 'B6_入口变空后仍可能恢复']


# ---------------------------------------------------------------- checker
def explore(cfg, max_states=5_000_000):
    init = initial(cfg)
    index = {init: 0}
    states = [init]
    parent = [-1]
    plabel = [None]
    depth = [0]
    succ_idx = []
    sp = state_props(cfg)
    tp = trans_props(cfg)
    first_state_viol = {}
    first_trans_viol = {}
    viol_count = {k: 0 for k in list(sp) + list(tp)}
    par_witness = None
    for name, f in sp.items():
        if not f(init):
            first_state_viol[name] = 0
            viol_count[name] += 1
    q = deque([0])
    n_trans = 0
    while q:
        si = q.popleft()
        s = states[si]
        mine = []
        for (lab, kind, i, t) in successors(cfg, s):
            n_trans += 1
            for name, f in tp.items():
                if not f(s, lab, kind, i, t):
                    viol_count[name] += 1
                    if name not in first_trans_viol:
                        first_trans_viol[name] = (si, lab, t)
            if par_witness is None and kind == 'write':
                for j, (ph, v, k) in enumerate(s[6]):
                    if j != i and ph in (APPLY, READY) and k >= 1:
                        par_witness = (si, lab, t)
                        break
            ti = index.get(t)
            if ti is None:
                ti = len(states)
                if ti >= max_states:
                    raise RuntimeError(f'{cfg.name}: state space exceeds {max_states}')
                index[t] = ti
                states.append(t)
                parent.append(si)
                plabel.append(lab)
                depth.append(depth[si] + 1)
                for name, f in sp.items():
                    if not f(t):
                        viol_count[name] += 1
                        if name not in first_state_viol:
                            first_state_viol[name] = ti
                q.append(ti)
            mine.append(ti)
        succ_idx.append(mine)

    def trace_to(ti):
        path = []
        while ti != -1:
            path.append(ti)
            ti = parent[ti]
        path.reverse()
        return [(plabel[x], states[x]) for x in path]

    res = {'config': cfg.name, 'params': cfg.describe(), 'states': len(states),
           'transitions': n_trans, 'props': {}}
    for name in sp:
        if name in first_state_viol:
            res['props'][name] = {'holds': False, 'violating_states': viol_count[name],
                                  'trace': trace_to(first_state_viol[name])}
        else:
            res['props'][name] = {'holds': True}
    for name in tp:
        if name in first_trans_viol:
            si, lab, t = first_trans_viol[name]
            res['props'][name] = {'holds': False, 'violating_transitions': viol_count[name],
                                  'trace': trace_to(si) + [(lab, t)]}
        else:
            res['props'][name] = {'holds': True}

    # ---- 进展性：AG EF good（从任何可达状态都还能到达好状态）+ 终止状态检查
    n = len(states)
    pred = [[] for _ in range(n)]
    for a, lst in enumerate(succ_idx):
        for b in lst:
            pred[b].append(a)
    terminal = [a for a in range(n) if not succ_idx[a]]
    res['terminal_states'] = len(terminal)
    # 可达图是否无环：无环 + 所有终止状态都好 ⇒ 只要系统不停步，好状态必然到达（AF good）
    indeg = [len(pred[b]) for b in range(n)]
    dq = deque(a for a in range(n) if indeg[a] == 0)
    seen = 0
    while dq:
        a = dq.popleft()
        seen += 1
        for b in succ_idx[a]:
            indeg[b] -= 1
            if indeg[b] == 0:
                dq.append(b)
    res['acyclic'] = (seen == n)

    def ag_ef(good):
        ok = [False] * n
        dq = deque()
        for a in range(n):
            if good(states[a]):
                ok[a] = True
                dq.append(a)
        while dq:
            b = dq.popleft()
            for a in pred[b]:
                if not ok[a]:
                    ok[a] = True
                    dq.append(a)
        bad = [a for a in range(n) if not ok[a]]
        bad_term = [a for a in terminal if not good(states[a])]
        if not bad:
            return {'holds': True, 'inevitable_if_acyclic': (seen == n)}
        first = min(bad, key=lambda a: depth[a])
        return {'holds': False, 'stuck_states': len(bad), 'bad_terminal_states': len(bad_term),
                'trace': trace_to(first)}

    N = cfg.N
    if cfg.marker != 'derived':
        res['props']['I5_已应用标记最终能到最新版本'] = ag_ef(lambda s: s[0] == N and s[2] == N)
    res['props']['B5_最新方案最终在所有入口生效'] = ag_ef(lambda s: s[0] == N and all(r == N for r in s[5]))
    res['props']['B6_入口变空后仍可能恢复'] = ag_ef(lambda s: all(r != NONE for r in s[5]))
    res['parallel_write_witness'] = trace_to(par_witness[0]) + [(par_witness[1], par_witness[2])] if par_witness else None
    return res


def trace_text(cfg, trace):
    lines = []
    for n, (lab, st) in enumerate(trace):
        lines.append(f'{n:2d}. {lab or "初始状态"}\n      {fmt_state(cfg, st)}')
    return '\n'.join(lines)


def trace_mermaid(cfg, trace, final_note=None):
    L = ['sequenceDiagram', '  participant P as 方案生成器', '  participant S as 方案库/已应用标记']
    for i in range(cfg.X):
        L.append(f'  participant E{i} as 执行器E{i}')
    L.append('  participant D as 入口目录')
    prev = trace[0][1]
    for lab, st in trace[1:]:
        actor = 'P' if lab.startswith('Planner') else lab.split()[0]
        if lab.startswith('Planner'):
            L.append(f'  P->>S: {lab[8:]}')
        elif '崩溃' in lab or '租约' in lab:
            L.append(f'  Note over {actor}: {lab}')
        elif '选取' in lab or '完成' in lab or '复查' in lab:
            L.append(f'  {actor}->>S: {lab[len(actor) + 1:]}')
        else:
            L.append(f'  {actor}->>D: {lab[len(actor) + 1:]}')
        if st[5] != prev[5]:
            L.append('  Note over D: ' + ', '.join(f'e{e}={fmt_v(r)}' for e, r in enumerate(st[5])))
        prev = st
    if final_note:
        L.append(f'  Note over D: {final_note}')
    return '\n'.join(L)


def find_spec_gap(cfg, target, max_states=5_000_000):
    """只沿「每一步都满足初始规格」的路径做 BFS，找最短的、以终止状态结束（系统已静止）、
    且终止状态满足 I5 目标（已应用标记 = 最新版本）但满足 target(state) 的完整执行。
    target 一般是「有入口为空」。返回 trace 或 None。"""
    sp = {k: f for k, f in state_props(cfg).items() if k in INITIAL_SPEC}
    tp = {k: f for k, f in trans_props(cfg).items() if k in INITIAL_SPEC}
    init = initial(cfg)
    if not all(f(init) for f in sp.values()):
        return None
    parent = {init: (None, None)}
    q = deque([init])
    while q:
        s = q.popleft()
        succ = successors(cfg, s)
        if not succ:
            i5 = s[0] == cfg.N and (cfg.marker == 'derived' or s[2] == cfg.N)
            if i5 and target(s):
                path = []
                x = s
                while x is not None:
                    px, lab = parent[x]
                    path.append((lab, x))
                    x = px
                return list(reversed(path))
            continue
        for (lab, kind, i, t) in succ:
            if not all(f(s, lab, kind, i, t) for f in tp.values()):
                continue
            if not all(f(t) for f in sp.values()):
                continue
            if t not in parent:
                parent[t] = (s, lab)
                if len(parent) > max_states:
                    raise RuntimeError('too many states')
                q.append(t)
    return None
