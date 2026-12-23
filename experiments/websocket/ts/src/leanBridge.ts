// 调用 Lean 编译出的 wscore 可执行文件，把 Lean 模型当作判定基准（oracle）。
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import path from 'node:path';
import type { EventType, WsEffect, WsState } from './types.ts';

export const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
export const WSCORE = path.join(ROOT, 'lean/.lake/build/bin/wscore');

export type OracleStep = { event: EventType; state: WsState; effects: WsEffect[]; violations: string[] };
export type ExploreResult = {
  model: string;
  maxRetries: number;
  stateCount: number;
  legallyReachableCount: number;
  edgeCount: number;
  legalEdgeCount: number;
  states: { id: number; state: WsState; path: EventType[]; legallyReachable: boolean }[];
  edges: { from: number; event: EventType; to: number; effects: WsEffect[]; violations: string[]; legal: boolean }[];
};
export type TableRow = {
  from: WsState;
  event: EventType;
  state: WsState;
  effects: WsEffect[];
  violations: string[];
  inv: boolean;
};
export type LogCheck = {
  model: string;
  events: number;
  ok: boolean;
  violations: { index: number; event: EventType; stateBefore: WsState; violated: string[] }[];
  finalState: WsState;
};

function run(args: string[], input = ''): unknown {
  const r = spawnSync(WSCORE, args, { input, encoding: 'utf8', maxBuffer: 256 * 1024 * 1024 });
  if (r.status !== 0) throw new Error(`wscore ${args.join(' ')} failed: ${r.stderr}`);
  return JSON.parse(r.stdout);
}

const opt = (model?: string, max?: number) => [
  ...(model ? ['--model', model] : []),
  ...(max !== undefined ? ['--max', String(max)] : []),
];

export const lean = {
  traces: (traces: EventType[][], model?: string) =>
    run(['trace', ...opt(model)], JSON.stringify(traces)) as OracleStep[][],
  explore: (model?: string, max?: number) => run(['explore', ...opt(model, max)]) as ExploreResult,
  table: (model?: string, max?: number) => run(['table', ...opt(model, max)]) as TableRow[],
  checkLog: (log: { type: EventType }[], model?: string) =>
    run(['checklog', ...opt(model)], JSON.stringify(log)) as LogCheck,
  matrix: () => run(['matrix']) as any,
  genTs: (max?: number) => {
    const r = spawnSync(WSCORE, ['gen-ts', ...opt(undefined, max)], { encoding: 'utf8' });
    if (r.status !== 0) throw new Error(r.stderr);
    return r.stdout;
  },
};
