import { isDeepStrictEqual } from 'node:util';
import { writeFileSync, mkdirSync } from 'node:fs';
import path from 'node:path';
import { EVENT_TYPES, initWs } from '../src/types.ts';
import type { EventType, Reducer, WsEffect, WsState } from '../src/types.ts';
import { ROOT } from '../src/leanBridge.ts';
import type { ExploreResult, OracleStep } from '../src/leanBridge.ts';

export const SRC = path.join(ROOT, 'ts/src');
export const RESULTS = path.join(ROOT, 'results');

/** 确定性 PRNG（mulberry32） */
export function rng(seed: number): () => number {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

/** 原文式随机序列：每步从 6 个事件中均匀抽取 */
export function randomTraces(seed: number, runs: number, steps: number): EventType[][] {
  const r = rng(seed);
  return Array.from({ length: runs }, () =>
    Array.from({ length: steps }, () => EVENT_TYPES[Math.floor(r() * EVENT_TYPES.length)]),
  );
}

/** 只抽“满足环境前提”的事件（在 Lean 可达图上随机游走） */
export function legalRandomTraces(seed: number, runs: number, steps: number, g: ExploreResult): EventType[][] {
  const r = rng(seed);
  const out = g.edges.reduce<Map<number, ExploreResult['edges']>>((m, e) => {
    if (e.legal) m.set(e.from, [...(m.get(e.from) ?? []), e]);
    return m;
  }, new Map());
  return Array.from({ length: runs }, () => {
    let at = 0;
    return Array.from({ length: steps }, () => {
      const cands = out.get(at)!;
      const e = cands[Math.floor(r() * cands.length)];
      at = e.to;
      return e.event;
    });
  });
}

export type Mismatch = {
  trace: number;
  step: number;
  event: EventType;
  expected: { state: WsState; effects: WsEffect[] };
  actual: { state: WsState; effects: WsEffect[] } | { error: string };
};

/** 差分：逐步比较 state 与 effects（原文的 deepStrictEqual 方式） */
export function diffTraces(reducer: Reducer, traces: EventType[][], oracle: OracleStep[][]): Mismatch | null {
  for (let t = 0; t < traces.length; t++) {
    let s = initWs();
    for (let i = 0; i < traces[t].length; i++) {
      const ev = traces[t][i];
      const exp = oracle[t][i];
      let act;
      try {
        act = reducer(s, { type: ev });
      } catch (e) {
        return { trace: t, step: i, event: ev, expected: exp, actual: { error: String(e) } };
      }
      if (!isDeepStrictEqual(act.state, exp.state) || !isDeepStrictEqual(act.effects, exp.effects)) {
        return { trace: t, step: i, event: ev, expected: { state: exp.state, effects: exp.effects }, actual: act };
      }
      s = act.state;
    }
  }
  return null;
}

export type Edge = { from: WsState; event: EventType; state: WsState; effects: WsEffect[]; legal: boolean };

export function edgesOf(g: ExploreResult): Edge[] {
  return g.edges.map((e) => ({
    from: g.states[e.from].state,
    event: e.event,
    state: g.states[e.to].state,
    effects: e.effects,
    legal: e.legal,
  }));
}

/** 穷举边差分：纯函数，直接以状态为输入 */
export function diffEdges(reducer: Reducer, edges: Edge[]): { checked: number; mismatches: (Edge & { actual: unknown })[] } {
  const mismatches: (Edge & { actual: unknown })[] = [];
  for (const e of edges) {
    let act: unknown;
    try {
      act = reducer({ ...e.from }, { type: e.event });
    } catch (err) {
      act = { error: String(err) };
    }
    const ok =
      typeof act === 'object' &&
      act !== null &&
      'state' in act &&
      isDeepStrictEqual((act as any).state, e.state) &&
      isDeepStrictEqual((act as any).effects, e.effects);
    if (!ok) mismatches.push({ ...e, actual: act });
  }
  return { checked: edges.length, mismatches };
}

export function save(name: string, obj: unknown): void {
  mkdirSync(RESULTS, { recursive: true });
  writeFileSync(path.join(RESULTS, `${name}.json`), JSON.stringify(obj, null, 2) + '\n');
}

let failures = 0;
export function expect(cond: boolean, msg: string): void {
  console.log(`  ${cond ? '✔' : '✘'} ${msg}`);
  if (!cond) failures++;
}
export function finish(): void {
  if (failures > 0) {
    console.log(`\n${failures} expectation(s) failed`);
    process.exit(1);
  }
}

export const fmtState = (s: WsState) =>
  `{c:${s.connected ? 1 : 0} r:${s.ready ? 1 : 0} w:${s.retryWaiting ? 1 : 0} k:${s.retryCount}}`;
