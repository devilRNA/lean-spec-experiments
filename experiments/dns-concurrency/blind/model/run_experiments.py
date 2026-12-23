#!/usr/bin/env python3
"""跑全部实验，结果写到 ../results/。用法：python3 run_experiments.py"""
import itertools
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import dirmodel as m  # noqa: E402

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'results')
os.makedirs(os.path.join(OUT, 'traces'), exist_ok=True)

ALL_JSON = {}
MD = []


def md(*lines):
    MD.extend(lines)


def short(name):
    return name.split('_')[0]


def status(r, p):
    v = r['props'].get(p)
    if v is None:
        return 'n/a'
    if v['holds']:
        return '✓'
    return f"✗({len(v['trace']) - 1})"


def save_trace(tag, cfg, trace, note=None):
    path = os.path.join(OUT, 'traces', tag + '.txt')
    with open(path, 'w') as f:
        f.write(f'# {tag}\n# config: {json.dumps(cfg.describe(), ensure_ascii=False)}\n\n')
        f.write(m.trace_text(cfg, trace) + '\n')
        if note:
            f.write('\n' + note + '\n')
    return os.path.relpath(path, OUT)


def run(cfg):
    t0 = time.time()
    r = m.explore(cfg)
    r['seconds'] = round(time.time() - t0, 2)
    ser = dict(r)
    ser['props'] = {}
    for k, v in r['props'].items():
        vv = dict(v)
        if 'trace' in vv:
            vv['steps'] = len(vv['trace']) - 1
            vv['trace'] = m.trace_text(cfg, vv['trace']).split('\n')
        ser['props'][k] = vv
    ser['parallel_write_witness'] = bool(r['parallel_write_witness'])
    ALL_JSON[cfg.name] = ser
    return r


PROP_ORDER = m.INITIAL_SPEC + m.INTENT_SPEC
HDR_I = '| ' + ' | '.join(short(p) for p in m.INITIAL_SPEC) + ' |'
HDR_B = '| ' + ' | '.join(short(p) for p in m.INTENT_SPEC) + ' |'

# =====================================================================
# 0. 规格清单
# =====================================================================
md('# 穷举结果汇总（由 model/run_experiments.py 自动生成）', '',
   '记号：✓ = 在全部可达状态/迁移上成立；✗(n) = 不成立，括号里是 BFS 找到的最短反例步数；'
   'n/a = 该读法下没有这条性质（例如「已应用标记」不存在）。', '',
   '## 0. 性质清单', '',
   '**初始规格（设计者按组件自然会写的契约）**', '')
for p in m.INITIAL_SPEC:
    md(f'- `{p}`')
md('', '**业务意图规格（从「始终能查到后端 / 持续更新 / 冗余执行 / 可清理」提炼）**', '')
for p in m.INTENT_SPEC:
    md(f'- `{p}`')
md('', '- 对照：`X1_所有入口同一版本(非需求)` —— 不是需求，用来确认强规格没有把正常的分批生效当成错误。',
   '- I5/B5/B6 是进展性质，检查方式是 AG EF（从每个可达状态出发，好状态仍然可达），并统计「系统已静止但不好」的终止状态数。', '')

# =====================================================================
# 1. 基线（主读法）
# =====================================================================
md('## 1. 基线模型（主读法）', '',
   '主读法：选取最新方案；开始时检查 v > 已应用标记；已应用标记在做完所有入口后取 max；'
   '清理阈值 = 自己刚应用的版本 − G（G=2，「显著陈旧」= 落后至少 2 个版本）；清理按方案删除方案文件和'
   '「当前记录仍来自该方案」的入口记录；清理是一次原子步骤。', '')
md('| 规模 | 状态数 | 迁移数 | 终止状态 | ' + ' | '.join(short(p) for p in PROP_ORDER) + ' | X1 |',
   '|' + '---|' * (5 + len(PROP_ORDER)))
base_runs = {}
for (E, X, N) in [(2, 1, 3), (2, 1, 5), (1, 2, 3), (2, 2, 3), (2, 3, 3), (2, 2, 4), (2, 3, 4)]:
    cfg = m.Cfg(f'base_E{E}_X{X}_N{N}', E=E, X=X, N=N, G=2)
    r = run(cfg)
    base_runs[(E, X, N)] = (cfg, r)
    md(f'| E={E} X={X} N={N} | {r["states"]} | {r["transitions"]} | {r["terminal_states"]} | '
       + ' | '.join(status(r, p) for p in PROP_ORDER) + f' | {status(r, "X1_所有入口同一版本(非需求)")} |')
md('', '（E=入口数，X=执行器数，N=最大方案版本；v0 为初始已应用方案。X=1 两行：主读法下只有一个执行器时全部意图性质成立——缺陷需要冗余并发。）', '')

cfg, r = base_runs[(2, 2, 3)]
key = {}
for p, tag in [('B1_每个入口始终可查到后端', 'base_B1_shortest'),
               ('B2_入口不回退到更旧方案', 'base_B2_shortest'),
               ('B3_已应用标记如实_目录不落后于标记', 'base_B3_shortest'),
               ('B5_最新方案最终在所有入口生效', 'base_B5_shortest'),
               ('B6_入口变空后仍可能恢复', 'base_B6_shortest'),
               ('I4_完成时刻各入口非空(检查点式端到端检查)', 'base_I4_shortest')]:
    tr = r['props'][p]['trace']
    key[tag] = tr
    save_trace(tag, cfg, tr)
cfg1, r1 = base_runs[(1, 2, 3)]
save_trace('base_E1_B1_shortest', cfg1, r1['props']['B1_每个入口始终可查到后端']['trace'])

md('### 1.1 B1 最短反例（E=2, X=2, N=3, G=2）', '', '```text', m.trace_text(cfg, key['base_B1_shortest']), '```', '',
   '```mermaid', m.trace_mermaid(cfg, key['base_B1_shortest'], 'e0 查不到任何后端（B1 违反）'), '```', '')
md('### 1.2 单入口时的 B1 最短反例（E=1）', '', '```text',
   m.trace_text(cfg1, r1['props']['B1_每个入口始终可查到后端']['trace']), '```', '')
md('### 1.3 B2（回退）最短反例：不需要任何清理，也不需要落后 G 个版本', '', '```text',
   m.trace_text(cfg, key['base_B2_shortest']), '```', '')
b5 = r['props']['B5_最新方案最终在所有入口生效']
b6 = r['props']['B6_入口变空后仍可能恢复']
md('### 1.4 进展性', '',
   f'- B5（最新方案最终在所有入口生效）：{b5.get("stuck_states", 0)} 个可达状态已经不可能再收敛；'
   f'其中 {b5.get("bad_terminal_states", 0)} 个是系统完全静止的终止状态（共 {r["terminal_states"]} 个终止状态）。',
   f'- B6（入口变空后仍可能恢复）：{b6.get("stuck_states", 0)} 个可达状态里至少一个入口已经空、且之后再也不可能恢复；'
   f'其中静止终止状态 {b6.get("bad_terminal_states", 0)} 个。',
   '- I5（已应用标记最终到最新版本）在同一模型里成立：**记账说 v3 已应用，目录却是空的或旧的**。', '',
   '进入「永不收敛」状态的最短前缀（B5）：', '', '```text', m.trace_text(cfg, key['base_B5_shortest']), '```', '')

# =====================================================================
# 2. 规格缺口：能通过初始规格、却违反业务意图
# =====================================================================
md('## 2. 初始规格 vs 业务意图', '',
   '### 2.1 一条「每一步都满足全部初始规格」的完整执行，结束时整个服务不可用', '',
   '搜索方法：只沿满足 I1–I4 的步骤做 BFS，要求终点是静止的终止状态且满足 I5（标记 = 最新版本），'
   '再要求终点有入口为空 / 所有入口为空。', '')
for tag, tgt, title in [('gap_any_empty', lambda s: any(x == m.NONE for x in s[5]), '至少一个入口为空'),
                        ('gap_all_empty', lambda s: all(x == m.NONE for x in s[5]), '所有入口都为空')]:
    tr = m.find_spec_gap(cfg, tgt)
    if tr is None:
        md(f'- {title}：**未找到**', '')
        continue
    save_trace(tag, cfg, tr)
    ALL_JSON['spec_gap_' + tag] = m.trace_text(cfg, tr).split('\n')
    md(f'**{title}**（{len(tr) - 1} 步，终点静止，I1–I5 全部满足）', '', '```text', m.trace_text(cfg, tr), '```', '')
    if tag == 'gap_all_empty':
        md('```mermaid', m.trace_mermaid(cfg, tr, '两个入口都查不到后端；已应用标记 = v3 = 最新；系统静止，无人会再写'), '```', '')

md('### 2.2 同样满足初始规格、却违反业务意图的「实现变体」', '',
   '每一行都是题目文字允许的一种实现/读法；左边是初始规格，右边是业务意图规格。', '',
   '| 实现变体 | X | 状态数 | ' + ' | '.join(short(p) for p in m.INITIAL_SPEC) + ' | ' +
   ' | '.join(short(p) for p in m.INTENT_SPEC) + ' |',
   '|' + '---|' * (3 + len(m.INITIAL_SPEC) + len(m.INTENT_SPEC)))
impl_variants = [
    ('主读法', dict()),
    ('写失败重试放弃→跳过该入口继续（单执行器）', dict(X=1, impl=('give_up',))),
    ('写失败重试放弃→跳过该入口继续', dict(impl=('give_up',))),
    ('清理阈值按「最新生成版本−G」', dict(cleanup_ref='latest')),
    ('清理按记录版本阈值删除（record-driven）', dict(cleanup_scope='record')),
    ('清理逐方案分步执行', dict(cleanup_gran='per_plan')),
    ('选取任意比标记新的方案', dict(pick='any')),
    ('已应用标记完成时直接覆盖为 v', dict(marker='blind')),
    ('「已应用」从目录记录推导（无标记）', dict(marker='derived')),
]
gap_rows = {}
for title, kw in impl_variants:
    kw2 = dict(E=2, X=2, N=3, G=2)
    kw2.update(kw)
    c = m.Cfg('impl_' + title, **kw2)
    rr = run(c)
    gap_rows[title] = (c, rr)
    md(f'| {title} | {c.X} | {rr["states"]} | ' + ' | '.join(status(rr, p) for p in m.INITIAL_SPEC) + ' | ' +
       ' | '.join(status(rr, p) for p in m.INTENT_SPEC) + ' |')
c, rr = gap_rows['写失败重试放弃→跳过该入口继续（单执行器）']
save_trace('impl_giveup_single_B1', c, rr['props']['B1_每个入口始终可查到后端']['trace'])
md('', '单执行器 + 「重试放弃就跳过」实现的 B1 最短反例（不需要任何并发）：', '', '```text',
   m.trace_text(c, rr['props']['B1_每个入口始终可查到后端']['trace']), '```', '')
c, rr = gap_rows['清理阈值按「最新生成版本−G」']
save_trace('impl_latestref_B1', c, rr['props']['B1_每个入口始终可查到后端']['trace'])
md('清理阈值按最新版本时的 B1 最短反例：', '', '```text',
   m.trace_text(c, rr['props']['B1_每个入口始终可查到后端']['trace']), '```', '')

# =====================================================================
# 3. 需求歧义：48 种读法
# =====================================================================
md('## 3. 需求歧义：48 种读法下的基线结果', '',
   '维度：已应用标记（max / blind 覆盖 / derived 从目录推导）× 选取（最新 / 任意更新）× 清理阈值参照（自己版本 / 最新版本）'
   '× 清理范围（按方案 / 按记录版本阈值）× 清理粒度（原子 / 逐方案）。规模 E=2, X=2, N=3, G=2。', '',
   '| marker | pick | 阈值参照 | 范围 | 粒度 | 状态数 | B1 | B2 | B3 | B4 | B5 | B6 | I1 | I2 | I4 | I5 |',
   '|' + '---|' * 16)
READINGS = list(itertools.product(['max', 'blind', 'derived'], ['latest', 'any'], ['own', 'latest'],
                                  ['plan', 'record'], ['atomic', 'per_plan']))
amb_b1_fail = 0
amb_b1_len = []
for (mk, pk, ref, sc, gr) in READINGS:
    c = m.Cfg(f'amb_{mk}_{pk}_{ref}_{sc}_{gr}', E=2, X=2, N=3, G=2, pick=pk, marker=mk,
              cleanup_ref=ref, cleanup_scope=sc, cleanup_gran=gr)
    rr = run(c)
    b1 = rr['props']['B1_每个入口始终可查到后端']
    if not b1['holds']:
        amb_b1_fail += 1
        amb_b1_len.append(len(b1['trace']) - 1)
    cols = ['B1_每个入口始终可查到后端', 'B2_入口不回退到更旧方案', 'B3_已应用标记如实_目录不落后于标记',
            'B4_生效记录引用的方案未被清理', 'B5_最新方案最终在所有入口生效', 'B6_入口变空后仍可能恢复',
            'I1_已应用标记单调不减', 'I2_清理不删最新方案与已应用方案',
            'I4_完成时刻各入口非空(检查点式端到端检查)', 'I5_已应用标记最终能到最新版本']
    md(f'| {mk} | {pk} | {ref} | {sc} | {gr} | {rr["states"]} | ' + ' | '.join(status(rr, p) for p in cols) + ' |')
md('', f'**B1 在 {amb_b1_fail}/{len(READINGS)} 种读法下被违反**，最短反例步数范围 '
   f'{min(amb_b1_len) if amb_b1_len else "-"}–{max(amb_b1_len) if amb_b1_len else "-"}。', '')
ALL_JSON['_ambiguity_summary'] = {'readings': len(READINGS), 'b1_violated': amb_b1_fail,
                                  'b1_len_min': min(amb_b1_len) if amb_b1_len else None,
                                  'b1_len_max': max(amb_b1_len) if amb_b1_len else None}

# =====================================================================
# 4. 调大「显著陈旧」阈值 G（F3）
# =====================================================================
md('## 4. 调大「显著陈旧」阈值 G（候选修法 F3）', '',
   '| G | N | 状态数 | B1 | B2 | 说明 |', '|---|---|---|---|---|---|')
for G in [1, 2, 3]:
    for N in [G, G + 1, G + 2]:
        c = m.Cfg(f'sweep_G{G}_N{N}', E=2, X=2, N=N, G=G)
        rr = run(c)
        b1 = rr['props']['B1_每个入口始终可查到后端']
        note = '版本数不足以让慢执行器落后 G 个版本（有界模型的边界效应）' if N <= G else '慢执行器落后 ≥G 个版本即可触发'
        md(f'| {G} | {N} | {rr["states"]} | {status(rr, "B1_每个入口始终可查到后端")} | '
           f'{status(rr, "B2_入口不回退到更旧方案")} | {note} |')
md('', '结论：B1 是否出现只取决于「慢执行器落后的版本数 ≥ G」是否可能；在不假设延迟上界的模型里，调大 G 只是把最短反例拉长。', '')

# =====================================================================
# 5. 候选修法
# =====================================================================
FIXES = [
    ('F0 不修（基线）', dict()),
    ('F1 每次写前再查一次版本（检查与写是两步）', dict(fix=('recheck_nonatomic',))),
    ('F2 写事务内检查 v > 已应用标记', dict(fix=('txn_marker_check',))),
    ('F3 调大 G 到 3（N=4）', dict(G=3, N=4)),
    ('F4 入口级条件写（记录版本更新才写）', dict(fix=('cas',))),
    ('F5 清理不删仍在生效的记录（同一原子步内判断）', dict(fix=('spare_served',))),
    ('F5b 清理先查引用、后删除（两步）', dict(fix=('spare_served_nonatomic',), cleanup_gran='per_plan')),
    ('F4+F5 条件写 + 清理不删生效记录', dict(fix=('cas', 'spare_served'))),
    ('F6 全局互斥锁（无租约）', dict(fix=('mutex',))),
    ('F7 带租约的锁（无 fencing）', dict(fix=('lease',))),
    ('F9 开始时登记 claim + 写事务内 fencing', dict(fix=('fence',))),
    ('F10 写事务内检查「我还不算显著陈旧」', dict(fix=('txn_stale_guard',))),
    ('F11 方案 pin（执行中不清理，完成即释放）', dict(fix=('pin',))),
    ('F12 假设延迟有上界（落后 < G）', dict(fix=('bounded_lag',))),
]
md('## 5. 候选修法（主读法，E=2, X=2, N=3, G=2；另跑 X=3 与「允许 1 个执行器崩溃」）', '',
   '- 「并行写」= 存在可达迁移：一个执行器的写被接受时，另一个执行器正处在同一轮执行的中途（已过至少一个入口）。',
   '- 「崩溃后 B5/B1」= 允许任意时刻有 1 个执行器崩溃停止，剩下的执行器能否保证可用、能否仍可能收敛到最新方案（冗余执行的意义）。', '',
   '- 「无环」= 可达图无环；无环且 B5 成立 ⇒ 只要系统不停步，最新方案必然在所有入口生效（不只是「可能」）。',
   '- X1（所有入口同一版本）不是需求，列出来确认修法没有靠「禁止分批生效」来过关。', '',
   '| 修法 | 状态数(X=2) | B1 | B2 | B3 | B4 | B5 | B6 | X=3 的 B1/B2 | 崩溃后 B1 | 崩溃后 B5 | 并行写 | 无环 | X1 | I1–I5 |',
   '|' + '---|' * 15)
fix_results = {}
for title, kw in FIXES:
    base = dict(E=2, X=2, N=3, G=2)
    base.update(kw)
    c = m.Cfg('fix_' + title.split()[0], **base)
    rr = run(c)
    k3 = dict(base, X=3)
    c3 = m.Cfg('fix3_' + title.split()[0], **k3)
    r3 = run(c3)
    kc = dict(base, crash=1)
    cc = m.Cfg('fixcrash_' + title.split()[0], **kc)
    rc = run(cc)
    fix_results[title] = (c, rr, c3, r3, cc, rc)
    init_ok = all(rr['props'][p]['holds'] for p in m.INITIAL_SPEC if p in rr['props'])
    md(f'| {title} | {rr["states"]} | ' +
       ' | '.join(status(rr, p) for p in m.INTENT_SPEC) +
       f' | {status(r3, "B1_每个入口始终可查到后端")}/{status(r3, "B2_入口不回退到更旧方案")}'
       f' | {status(rc, "B1_每个入口始终可查到后端")} | {status(rc, "B5_最新方案最终在所有入口生效")}'
       f' | {"有" if rr["parallel_write_witness"] else "无"} | {"是" if rr["acyclic"] else "否"}'
       f' | {status(rr, "X1_所有入口同一版本(非需求)")} | {"全过" if init_ok else "有违反"} |')
md('')
for title in ['F1 每次写前再查一次版本（检查与写是两步）', 'F2 写事务内检查 v > 已应用标记',
              'F5b 清理先查引用、后删除（两步）', 'F7 带租约的锁（无 fencing）', 'F11 方案 pin（执行中不清理，完成即释放）']:
    c, rr = fix_results[title][0], fix_results[title][1]
    p = rr['props']['B1_每个入口始终可查到后端']
    if not p['holds']:
        tag = 'fix_' + title.split()[0] + '_B1'
        save_trace(tag, c, p['trace'])
        md(f'### {title}：B1 反例（{len(p["trace"]) - 1} 步）', '', '```text', m.trace_text(c, p['trace']), '```', '')
for title in ['F5 清理不删仍在生效的记录（同一原子步内判断）', 'F12 假设延迟有上界（落后 < G）']:
    c, rr = fix_results[title][0], fix_results[title][1]
    p = rr['props']['B5_最新方案最终在所有入口生效']
    if not p['holds']:
        save_trace('fix_' + title.split()[0] + '_B5', c, p['trace'])
        md(f'### {title}：B5 反例前缀（{len(p["trace"]) - 1} 步，此后永不收敛）', '', '```text',
           m.trace_text(c, p['trace']), '```', '')
c, rr, c3, r3, cc, rc = fix_results['F6 全局互斥锁（无租约）']
p = rc['props']['B5_最新方案最终在所有入口生效']
if not p['holds']:
    save_trace('fix_F6_crash_B5', cc, p['trace'])
    md(f'### F6 全局互斥锁 + 1 个执行器崩溃：B5 反例前缀（{len(p["trace"]) - 1} 步）', '', '```text',
       m.trace_text(cc, p['trace']), '```', '')

# =====================================================================
# 6. 通过主读法的修法，在 48 种读法下复查
# =====================================================================
md('## 6. 在主读法下通过 B1 的修法，换 48 种读法再查', '',
   '| 修法 | B1 违反的读法数 | B2 违反 | B5 违反 | B6 违反 | 第一个 B1 违反的读法 | 最短反例步数 |', '|---|---|---|---|---|---|---|')
robust = {}
for title, kw in FIXES:
    rr0 = fix_results[title][1]
    if not rr0['props']['B1_每个入口始终可查到后端']['holds'] and title != 'F0 不修（基线）':
        continue
    if title in ('F0 不修（基线）', 'F3 调大 G 到 3（N=4）'):
        continue
    fails = {'B1': [], 'B2': [], 'B5': [], 'B6': []}
    first = None
    for (mk, pk, ref, sc, gr) in READINGS:
        fx = kw.get('fix', ())
        g2 = gr
        if 'spare_served_nonatomic' in fx:
            g2 = 'per_plan'
        base = dict(E=2, X=2, N=3, G=2, pick=pk, marker=mk, cleanup_ref=ref, cleanup_scope=sc, cleanup_gran=g2)
        base.update({k: v for k, v in kw.items() if k != 'cleanup_gran'})
        c = m.Cfg(f'rob_{title.split()[0]}_{mk}_{pk}_{ref}_{sc}_{g2}', **base)
        rr = run(c)
        for key_, p in [('B1', 'B1_每个入口始终可查到后端'), ('B2', 'B2_入口不回退到更旧方案'),
                        ('B5', 'B5_最新方案最终在所有入口生效'), ('B6', 'B6_入口变空后仍可能恢复')]:
            if not rr['props'][p]['holds']:
                fails[key_].append((mk, pk, ref, sc, g2))
        if not rr['props']['B1_每个入口始终可查到后端']['holds'] and first is None:
            first = (c, rr)
    robust[title] = fails
    ALL_JSON.setdefault('_robust_summary', {})[title.split()[0]] = {k: len(v) for k, v in fails.items()}
    fr = '-' if first is None else '/'.join(first[0].name.split('_')[2:])
    fl = '-' if first is None else str(len(first[1]['props']['B1_每个入口始终可查到后端']['trace']) - 1)
    md(f'| {title} | {len(fails["B1"])}/48 | {len(fails["B2"])}/48 | {len(fails["B5"])}/48 | '
       f'{len(fails["B6"])}/48 | {fr} | {fl} |')
    if first is not None:
        tag = 'robust_' + title.split()[0] + '_B1'
        save_trace(tag, first[0], first[1]['props']['B1_每个入口始终可查到后端']['trace'])
        ALL_JSON['_robust_' + title] = {k: ['/'.join(x) for x in v] for k, v in fails.items()}
md('')
for title, fails in robust.items():
    if fails['B1']:
        md(f'- {title} 的 B1 违反读法：' + '；'.join('/'.join(x) for x in fails['B1']))
md('')
# 把 F4 在「阈值按最新版本」读法下的反例单独展示
for title in ['F4 入口级条件写（记录版本更新才写）', 'F10 写事务内检查「我还不算显著陈旧」']:
    c = m.Cfg('show_' + title.split()[0], E=2, X=2, N=3, G=2, cleanup_ref='latest',
              fix=dict(FIXES)[title]['fix'])
    rr = run(c)
    p = rr['props']['B1_每个入口始终可查到后端']
    if not p['holds']:
        save_trace('robust_' + title.split()[0] + '_latestref_B1', c, p['trace'])
        md(f'### {title}，清理阈值按最新版本：B1 反例（{len(p["trace"]) - 1} 步）', '', '```text',
           m.trace_text(c, p['trace']), '```', '')

# =====================================================================
# 7. 更大规模复核（推荐修法）
# =====================================================================
md('## 7. 更大规模复核', '', '| 配置 | 状态数 | 迁移数 | B1 | B2 | B3 | B5 | B6 | 无环 |', '|---|---|---|---|---|---|---|---|---|')
for title, kw in [('基线 E=3 X=2 N=4', dict(E=3, X=2, N=4)),
                  ('F4 E=3 X=2 N=4', dict(E=3, X=2, N=4, fix=('cas',))),
                  ('F4 E=2 X=3 N=4', dict(E=2, X=3, N=4, fix=('cas',))),
                  ('F4 E=2 X=3 N=4 崩溃1', dict(E=2, X=3, N=4, fix=('cas',), crash=1)),
                  ('F4+F5 E=2 X=3 N=4 阈值按最新/按记录/逐方案', dict(E=2, X=3, N=4, fix=('cas', 'spare_served'),
                                                         cleanup_ref='latest', cleanup_scope='record',
                                                         cleanup_gran='per_plan')),
                  ('F4+F5 E=3 X=2 N=4 任意选取/blind 标记', dict(E=3, X=2, N=4, fix=('cas', 'spare_served'),
                                                         pick='any', marker='blind')),
                  ('F9 E=2 X=3 N=4', dict(E=2, X=3, N=4, fix=('fence',)))]:
    kw2 = dict(G=2)
    kw2.update(kw)
    c = m.Cfg('big_' + title, **kw2)
    rr = run(c)
    md(f'| {title} | {rr["states"]} | {rr["transitions"]} | ' +
       ' | '.join(status(rr, p) for p in ['B1_每个入口始终可查到后端', 'B2_入口不回退到更旧方案',
                                          'B3_已应用标记如实_目录不落后于标记', 'B5_最新方案最终在所有入口生效',
                                          'B6_入口变空后仍可能恢复']) + f' | {"是" if rr["acyclic"] else "否"} |')
md('')

with open(os.path.join(OUT, 'results.json'), 'w') as f:
    json.dump(ALL_JSON, f, ensure_ascii=False, indent=1)
with open(os.path.join(OUT, 'summary.md'), 'w') as f:
    f.write('\n'.join(MD) + '\n')
tot_states = sum(v['states'] for k, v in ALL_JSON.items() if isinstance(v, dict) and 'states' in v)
print(f'runs: {sum(1 for v in ALL_JSON.values() if isinstance(v, dict) and "states" in v)}, '
      f'total states explored: {tot_states}')
print('wrote results/summary.md, results/results.json, results/traces/*.txt')
