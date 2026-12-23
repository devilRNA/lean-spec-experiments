// 阶段 B：穷举可达转换 + 自动测试生成 + Lean 生成转换表
import { mkdirSync, writeFileSync } from 'node:fs';
import { isDeepStrictEqual } from 'node:util';
import path from 'node:path';
import { lean, ROOT } from '../src/leanBridge.ts';
import type { ExploreResult } from '../src/leanBridge.ts';
import { VARIANTS } from '../src/variants.ts';
import { reduceWs } from '../src/reducer.ts';
import { initWs } from '../src/types.ts';
import type { EventType, Reducer } from '../src/types.ts';
import { makeTableReducer } from '../src/reducerGen.ts';
import { measureBranches } from '../tools/branchcov.ts';
import { diffEdges, edgesOf, expect, finish, legalRandomTraces, randomTraces, save, SRC } from './util.ts';
import type { Edge } from './util.ts';

const out: Record<string, unknown> = {};

// ── B1 可达性分析 ─────────────────────────────────────────────
console.log('\n[B1] Lean BFS 可达性分析');
const g = lean.explore();
const edges = edgesOf(g);
const legal = edges.filter((e) => e.legal);
const faultInj = edges.filter((e) => !e.legal);
console.log(`  状态上界 2^3×4 = 32，单步组合上界 32×6 = 192`);
console.log(`  实际可达状态 ${g.stateCount}（只用合法事件可达 ${g.legallyReachableCount}），可达边 ${g.edgeCount}`);
console.log(`  其中合法边 ${legal.length}，故障注入边（违反 noAck/noSpuriousTimer）${faultInj.length}`);
for (const s of g.states) console.log(`   s${s.id} ${JSON.stringify(s.state)}  ← [${s.path.join(', ')}]`);
expect(g.stateCount === 10 && g.edgeCount === 60 && legal.length === 48 && faultInj.length === 12, '可达 10 状态 / 60 边（Lean 定理 reach_length 已证明）');
out.B1 = { stateUpper: 32, pairUpper: 192, ...g, legalEdges: legal.length, faultEdges: faultInj.length };

// ── B2 穷举差分 ───────────────────────────────────────────────
console.log('\n[B2] 穷举差分测试（每条可达边 1 个单步测试）');
const B2: Record<string, unknown> = {};
{
  const r = diffEdges(VARIANTS.fixed, edges);
  expect(r.mismatches.length === 0, `手写 TS（修正版）通过全部 ${r.checked} 条可达边`);
  // 路径重放：TS 用自己的转换也能走到同一状态
  let replayOk = 0;
  for (const s of g.states) {
    let st = initWs();
    for (const ev of s.path) st = reduceWs(st, { type: ev }).state;
    if (isDeepStrictEqual(st, s.state)) replayOk++;
  }
  expect(replayOk === g.stateCount, `按最短路径重放，TS 到达全部 ${replayOk} 个状态`);
  const v0 = diffEdges(VARIANTS.v0, edges);
  console.log(`  v0（原 Bug）不一致边：${v0.mismatches.length}（${v0.mismatches.map((m) => `${JSON.stringify(m.from)}--${m.event}`).join('; ')}）`);
  expect(v0.mismatches.length > 0, '穷举差分检出 v0');
  const gd = diffEdges(VARIANTS.guarded, edges);
  console.log(`  guarded（加守卫）不一致边：${gd.mismatches.length}，全部为故障注入边：${gd.mismatches.every((m) => !m.legal)}`);
  expect(gd.mismatches.length > 0 && gd.mismatches.every((m) => !m.legal), '加守卫版只在“违反前提”的输入上与模型不同 —— 需要区分合法事件与故障注入');

  const table = lean.table();
  const dom: Edge[] = table.map((t) => ({ from: t.from, event: t.event, state: t.state, effects: t.effects, legal: t.violations.length === 0 }));
  const d = diffEdges(VARIANTS.fixed, dom);
  expect(d.mismatches.length === 0, `全定义域 ${dom.length} 个状态—事件组合也一致（含不可达状态）`);

  // 覆盖率：只用合法边 vs 全部可达边 vs 原文随机 200 步
  const covLegal = await measureBranches<{ reduceWs: Reducer }>(path.join(SRC, 'reducer.ts'), (m) => diffEdges(m.reduceWs, legal));
  const covAll = await measureBranches<{ reduceWs: Reducer }>(path.join(SRC, 'reducer.ts'), (m) => diffEdges(m.reduceWs, edges));
  console.log(`  分支覆盖：合法边 ${legal.length} 条 → ${covLegal.covered}/${covLegal.total}` +
    (covLegal.uncovered.length ? `（未覆盖：${covLegal.uncovered.map((u) => `L${u.line} ${u.label}`).join('; ')}）` : ''));
  console.log(`  分支覆盖：全部可达边 ${edges.length} 条 → ${covAll.covered}/${covAll.total}`);
  expect(covLegal.covered === 21 && covLegal.total === 22 && covLegal.uncovered[0].kind === 'if-then' &&
    covLegal.uncovered[0].label === 'if (!s.connected)', 'Contract-only tests skip the disconnected helloAck guard');
  expect(covAll.covered === 22 && covAll.total === 22, '穷举可达边达到 100% 分支覆盖（包括重试上限分支）');
  B2.fixedMismatches = r.mismatches.length;
  B2.v0Mismatches = v0.mismatches;
  B2.guardedMismatches = gd.mismatches;
  B2.domainChecked = dom.length;
  B2.coverageLegalOnly = covLegal;
  B2.coverageAllEdges = covAll;
}
out.B2 = B2;

// ── B3 原文随机测试的盲区：解析计算 + 经验统计 ───────────────────
console.log('\n[B3] 随机测试为何漏掉重试上限分支（解析 + 1000 个种子的经验值）');
{
  const giveUp = g.edges.findIndex((e) => g.states[e.from].state.connected && g.states[e.from].state.retryCount === 3 && e.event === 'socketClosed');
  const next = new Map<string, number>();
  g.edges.forEach((e, i) => next.set(`${e.from}:${e.event}`, i));
  // 马尔可夫链：每步均匀抽 6 个事件，求 L 步内走过“放弃边”的概率
  const probHit = (L: number, legalOnly: boolean) => {
    let dist = new Map<number, number>([[0, 1]]); // 尚未命中的概率质量
    let hit = 0;
    for (let i = 0; i < L; i++) {
      const nd = new Map<number, number>();
      for (const [s, p] of dist) {
        const outs = g.edges.filter((e) => e.from === s && (!legalOnly || e.legal));
        for (const e of outs) {
          const q = p / outs.length;
          if (g.edges.indexOf(e) === giveUp) hit += q;
          else nd.set(e.to, (nd.get(e.to) ?? 0) + q);
        }
      }
      dist = nd;
    }
    return hit;
  };
  const p10 = probHit(10, false);
  const p10L = probHit(10, true);
  const per20 = (p: number) => 1 - (1 - p) ** 20;
  const need = (p: number) => Math.ceil(Math.log(0.05) / Math.log(1 - p));
  console.log(`  均匀随机：单条 10 步命中概率 ${p10.toExponential(3)}；20 条命中概率 ${(per20(p10) * 100).toFixed(3)}%；达到 95% 需约 ${need(p10).toLocaleString()} 条`);
  console.log(`  只抽合法事件：单条 10 步 ${p10L.toExponential(3)}；20 条 ${(per20(p10L) * 100).toFixed(3)}%；达到 95% 需约 ${need(p10L).toLocaleString()} 条`);
  // 经验：1000 个种子，各 20×10
  let seedsHit = 0;
  let seedsAllEdges = 0;
  const edgeCovered: number[] = [];
  for (let seed = 1; seed <= 1000; seed++) {
    const tr = randomTraces(seed, 20, 10);
    const seen = new Set<number>();
    for (const t of tr) {
      let at = 0;
      for (const ev of t) {
        const i = next.get(`${at}:${ev}`)!;
        seen.add(i);
        at = g.edges[i].to;
      }
    }
    if (seen.has(giveUp)) seedsHit++;
    if (seen.size === g.edges.length) seedsAllEdges++;
    edgeCovered.push(seen.size);
  }
  const avgEdges = edgeCovered.reduce((a, b) => a + b, 0) / edgeCovered.length;
  console.log(`  经验：1000 个种子中，命中放弃分支 ${seedsHit} 次；覆盖全部 60 条边 ${seedsAllEdges} 次；平均覆盖 ${avgEdges.toFixed(1)}/60 条边`);
  // 合法事件随机游走也统计一次
  let seedsHitLegal = 0;
  for (let seed = 1; seed <= 1000; seed++) {
    const tr = legalRandomTraces(seed, 20, 10, g);
    if (tr.some((t) => { let at = 0; for (const ev of t) { const i = next.get(`${at}:${ev}`)!; if (i === giveUp) return true; at = g.edges[i].to; } return false; })) seedsHitLegal++;
  }
  console.log(`  经验（只抽合法事件）：1000 个种子中命中 ${seedsHitLegal} 次`);
  expect(per20(p10) < 0.01, '原文配置（20×10 均匀随机）命中重试上限分支的概率 < 1%：漏掉它是结构性的，不是运气');
  out.B3 = { p10, p10Legal: p10L, p20: per20(p10), p20Legal: per20(p10L), tracesFor95: need(p10), tracesFor95Legal: need(p10L), seedsHit, seedsHitLegal, seedsAllEdges, avgEdges };
}

// ── B4 Lean 生成转换表，取代手写 Reducer ─────────────────────────
console.log('\n[B4] Lean 生成转换表 → 查表 Reducer');
{
  const gen = VARIANTS.generated;
  const table = lean.table();
  const dom: Edge[] = table.map((t) => ({ from: t.from, event: t.event, state: t.state, effects: t.effects, legal: t.violations.length === 0 }));
  const d1 = diffEdges(gen, dom);
  const d2 = diffEdges(gen, edges);
  expect(d1.mismatches.length === 0 && d2.mismatches.length === 0, `查表 Reducer 与 Lean 可执行文件在 ${dom.length} 个组合 + ${edges.length} 条可达边上一致（独立路径交叉核对生成器）`);
  let threw = false;
  try {
    gen({ connected: true, ready: false, retryWaiting: false, retryCount: 4 }, { type: 'socketClosed' });
  } catch (e) {
    threw = e instanceof RangeError;
  }
  expect(threw, '定义域外输入（retryCount=4）被运行时接口拒绝，而不是静默返回');

  // 需求变更实验：MAX_RETRIES 3 → 5
  console.log('\n  需求变更实验：最大重试次数 3 → 5');
  const tmp = path.join(ROOT, 'ts/.mutants');
  mkdirSync(tmp, { recursive: true });
  const src5 = lean.genTs(5).replace("from '../types.ts'", "from '../src/types.ts'");
  writeFileSync(path.join(tmp, 'wsTable_max5.ts'), src5);
  const mod5 = await import(path.join(tmp, 'wsTable_max5.ts'));
  const gen5 = makeTableReducer(mod5.TABLE, mod5.GEN_MAX_RETRIES, mod5.GEN_ROW_COUNT);
  const g5 = lean.explore('fixed', 5);
  const e5 = edgesOf(g5);
  const gen5d = diffEdges(gen5, e5);
  const hand5d = diffEdges(reduceWs, e5);
  console.log(`  新模型可达 ${g5.stateCount} 状态 / ${g5.edgeCount} 边；生成表 ${mod5.GEN_ROW_COUNT} 行`);
  console.log(`  重新生成的查表 Reducer：不一致 ${gen5d.mismatches.length} 条`);
  console.log(`  未修改的手写 TS：不一致 ${hand5d.mismatches.length} 条（例：${hand5d.mismatches.slice(0, 2).map((m) => `${JSON.stringify(m.from)}--${m.event}`).join('; ')}）`);
  expect(g5.stateCount === 14 && e5.length === 84 && mod5.GEN_ROW_COUNT === 288 &&
    gen5d.mismatches.length === 0 && hand5d.mismatches.length === 2, '生成方案只需重新生成；手写方案被穷举差分拦下，必须人工同步');
  out.B4 = {
    generatedDomainMismatches: d1.mismatches.length,
    generatedEdgeMismatches: d2.mismatches.length,
    outOfDomainRejected: threw,
    max5: { states: g5.stateCount, edges: g5.edgeCount, rows: mod5.GEN_ROW_COUNT, generatedMismatches: gen5d.mismatches.length, handwrittenMismatches: hand5d.mismatches.length },
  };
}

save('b_exhaustive', out);
finish();
