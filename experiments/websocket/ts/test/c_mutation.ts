// 阶段 C（+B 的对照）：变异测试
//  1) Lean 模型级：12 个变异体 × 13 条性质（原文 4 条 + 新增 9 条）
//  2) TS 实现级：同一组变异体的 TS 镜像 + 自动 AST 变异体，比较随机差分与穷举差分的检出能力
import { mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import path from 'node:path';
import ts from 'typescript';
import { lean, ROOT } from '../src/leanBridge.ts';
import type { EventType, Reducer } from '../src/types.ts';
import { diffEdges, diffTraces, edgesOf, expect, finish, randomTraces, save, SRC } from './util.ts';
import type { Edge } from './util.ts';

const MUT = path.join(ROOT, 'ts/.mutants/c');
rmSync(MUT, { recursive: true, force: true });
mkdirSync(MUT, { recursive: true });
const reducerSrc = readFileSync(path.join(SRC, 'reducer.ts'), 'utf8');

// ── 1) Lean 模型级矩阵 ─────────────────────────────────────────
console.log('\n[C1] Lean 模型级：变异体 × 性质（. = 通过，X = 找到反例）');
const matrix = lean.matrix();
const propIds: string[] = matrix.properties.map((p: any) => p.id);
const short = (id: string) => id.split('_')[0];
console.log('  ' + 'mutant'.padEnd(30) + propIds.map((p) => short(p).padStart(4)).join(''));
for (const m of matrix.mutants) {
  console.log('  ' + m.name.padEnd(30) + propIds.map((p) => (m.pass[p] ? '.' : 'X').padStart(4)).join(''));
}
const articleIds = propIds.filter((_, i) => matrix.properties[i].origin === 'article');
const addedIds = propIds.filter((_, i) => matrix.properties[i].origin === 'added');
const bugs = matrix.mutants.filter((m: any) => m.kind === 'bug');
const killedBy = (ids: string[]) => bugs.filter((m: any) => ids.some((p) => !m.pass[p])).length;
console.log(`  真实 Bug 变异体 ${bugs.length} 个：原文 4 条性质检出 ${killedBy(articleIds)} 个；加上新增性质检出 ${killedBy(propIds)} 个`);
expect(Object.values(matrix.reference).every(Boolean), '正确模型通过全部 13 条性质');
const m02 = matrix.mutants.find((m: any) => m.name === 'm02_disconnect_no_cancel');
expect(articleIds.every((p) => m02.pass[p]) && m02.pass['N0_stays_off_under_contract'], 'm02（删 cancelRetry）通过原文全部性质，连“按原文前提剪枝的轨迹性质”也通过');
expect(!m02.pass['N1_disconnect_cancels_retry'] && !m02.pass['N2_resource_coherent'] && !m02.pass['N3_stays_off_physical'], 'm02 被副作用义务 / 资源一致性 / 物理轨迹性质检出');
expect(bugs.length === 10 && killedBy(articleIds) === 3 && killedBy(propIds) === bugs.length, '新增性质后，全部真实 Bug 变异体都能被至少一条性质检出');

// ── 2) TS 实现级变异体 ─────────────────────────────────────────
type MutantSrc = { id: string; origin: 'hand' | 'auto'; desc: string; src: string };
const mutants: MutantSrc[] = [];
const hand: [string, string, string, string][] = [
  ['m01_disconnect_keeps_retry', 'Disconnect leaves the retry timer running and the flag set',
    "      if (s.retryWaiting) effects.push('cancelRetry');\n      return { state: { connected: false, ready: false, retryWaiting: false, retryCount: 0 }, effects };",
    '      return { state: { ...s, connected: false, ready: false, retryCount: 0 }, effects };'],
  ['m02_disconnect_no_cancel', 'Disconnect resets the flags but omits cancelRetry', "      if (s.retryWaiting) effects.push('cancelRetry');\n", ''],
  ['m03_retry_boundary_gt', 'Change >= to > and allow one extra retry', 's.retryCount >= MAX_RETRIES', 's.retryCount > MAX_RETRIES'],
  ['m04_retry_boundary_early', 'Stop one retry early', 's.retryCount >= MAX_RETRIES', 's.retryCount >= MAX_RETRIES - 1'],
  ['m05_never_retry', 'Never retry after a close', 'if (s.retryCount >= MAX_RETRIES) {', 'if (true) {'],
  ['m06_connect_no_cancel', 'Keep the pending timer on a fresh connect', "s.retryWaiting ? ['cancelRetry', 'openSocket'] : ['openSocket']", "['openSocket']"],
  ['m07_ack_no_reset_count', 'Keep the retry count on helloAck', '{ ...s, ready: true, retryCount: 0 }', '{ ...s, ready: true }'],
  ['m08_disconnect_no_close', 'Omit closeSocket on disconnect', "      if (s.connected) effects.push('closeSocket');\n", ''],
  ['m09_connect_keeps_count', 'Keep the retry count on a fresh connect',
    'connected: true, ready: false, retryWaiting: false, retryCount: 0 }', 'connected: true, ready: false, retryWaiting: false, retryCount: s.retryCount }'],
  ['m10_hello_when_disconnected', 'Send hello even when disconnected', "effects: s.connected ? ['sendHello'] : []", "effects: ['sendHello']"],
  ['m11_disconnect_effect_order', 'Swap the order of disconnect effects',
    "      if (s.connected) effects.push('closeSocket');\n      if (s.retryWaiting) effects.push('cancelRetry');",
    "      if (s.retryWaiting) effects.push('cancelRetry');\n      if (s.connected) effects.push('closeSocket');"],
  ['m12_timer_guarded', 'Ignore stale timers',
    "    case 'retryTimerFired':\n", "    case 'retryTimerFired':\n      if (!s.retryWaiting) return { state: s, effects: [] };\n"],
];
for (const [id, desc, from, to] of hand) {
  if (reducerSrc.split(from).length !== 2) throw new Error(`patch anchor not unique: ${id}`);
  mutants.push({ id, origin: 'hand', desc, src: reducerSrc.replace(from, to) });
}

// 自动 AST 变异（经典算子）
{
  const sf = ts.createSourceFile('reducer.ts', reducerSrc, ts.ScriptTarget.Latest, true);
  const seen = new Set<string>([reducerSrc, ...mutants.map((m) => m.src)]);
  const lineOf = (n: ts.Node) => sf.getLineAndCharacterOfPosition(n.getStart(sf)).line + 1;
  let k = 0;
  const add = (n: ts.Node, start: number, end: number, rep: string, op: string) => {
    const src = reducerSrc.slice(0, start) + rep + reducerSrc.slice(end);
    if (seen.has(src)) return;
    seen.add(src);
    const orig = reducerSrc.slice(start, end).replace(/\s+/g, ' ').slice(0, 40);
    mutants.push({ id: `a${String(++k).padStart(3, '0')}`, origin: 'auto', desc: `L${lineOf(n)} ${op}: ${orig} → ${rep.replace(/\s+/g, ' ').slice(0, 40)}`, src });
  };
  const REL = ['>=', '>', '<=', '<', '===', '!=='];
  const visit = (n: ts.Node) => {
    if (ts.isBinaryExpression(n)) {
      const op = n.operatorToken.getText(sf);
      if (REL.includes(op)) for (const r of REL) if (r !== op) add(n, n.operatorToken.getStart(sf), n.operatorToken.getEnd(), r, 'ROR');
      if (op === '+') add(n, n.operatorToken.getStart(sf), n.operatorToken.getEnd(), '-', 'AOR');
    }
    if (n.kind === ts.SyntaxKind.TrueKeyword) add(n, n.getStart(sf), n.getEnd(), 'false', 'BLR');
    if (n.kind === ts.SyntaxKind.FalseKeyword) add(n, n.getStart(sf), n.getEnd(), 'true', 'BLR');
    if (ts.isPrefixUnaryExpression(n) && n.operator === ts.SyntaxKind.ExclamationToken)
      add(n, n.getStart(sf), n.getEnd(), n.operand.getText(sf), 'UOD');
    if (ts.isIfStatement(n)) {
      add(n, n.expression.getStart(sf), n.expression.getEnd(), `!(${n.expression.getText(sf)})`, 'COI');
      add(n, n.expression.getStart(sf), n.expression.getEnd(), 'true', 'CCT');
      add(n, n.expression.getStart(sf), n.expression.getEnd(), 'false', 'CCF');
    }
    if (ts.isConditionalExpression(n)) {
      add(n, n.condition.getStart(sf), n.condition.getEnd(), `!(${n.condition.getText(sf)})`, 'COI');
    }
    if (ts.isNumericLiteral(n)) {
      const v = Number(n.text);
      add(n, n.getStart(sf), n.getEnd(), String(v + 1), 'LVR');
      if (v > 0) add(n, n.getStart(sf), n.getEnd(), String(v - 1), 'LVR');
    }
    if (ts.isArrayLiteralExpression(n) && n.elements.length > 0) {
      n.elements.forEach((el, i) => {
        const rest = n.elements.filter((_, j) => j !== i).map((e) => e.getText(sf));
        add(n, n.getStart(sf), n.getEnd(), `[${rest.join(', ')}]`, 'ADL');
      });
    }
    if (ts.isExpressionStatement(n) && n.getText(sf).includes('.push(')) add(n, n.getStart(sf), n.getEnd(), '', 'SDL');
    if (ts.isObjectLiteralExpression(n)) {
      n.properties.forEach((p) => {
        if (ts.isPropertyAssignment(p) && n.parent && ts.isPropertyAssignment(n.parent) && n.parent.name.getText(sf) === 'state') {
          const end = reducerSrc.slice(p.getEnd()).startsWith(',') ? p.getEnd() + 1 : p.getEnd();
          add(p, p.getStart(sf), end, '', 'PDL');
        }
      });
    }
    ts.forEachChild(n, visit);
  };
  visit(sf);
}

// 写出变异体文件，一次 tsc 判定哪些会被类型检查拦下
for (const m of mutants) {
  writeFileSync(path.join(MUT, `${m.id}.ts`), m.src.replaceAll("'./types.ts'", "'../../src/types.ts'"));
}
writeFileSync(
  path.join(MUT, 'tsconfig.json'),
  JSON.stringify({ extends: '../../tsconfig.json', include: ['./*.ts'], compilerOptions: { noUnusedLocals: false } }),
);
const tsc = spawnSync(path.join(ROOT, 'ts/node_modules/.bin/tsc'), ['--noEmit', '-p', MUT], { encoding: 'utf8' });
if (tsc.error || tsc.signal || ![0, 1, 2].includes(tsc.status ?? -1)) {
  throw tsc.error ?? new Error(tsc.stderr || 'tsc failed');
}
const typeRejected = new Set<string>();
for (const line of tsc.stdout.split('\n')) {
  const m = line.match(/([a-z0-9_]+)\.ts\(\d+,\d+\): error/);
  if (m) typeRejected.add(m[1]);
}

// 判定基准（Lean）
const g = lean.explore();
const edges = edgesOf(g);
const legal = edges.filter((e) => e.legal);
const table = lean.table();
const domain: Edge[] = table.map((t) => ({ from: t.from, event: t.event, state: t.state, effects: t.effects, legal: t.violations.length === 0 }));
const SEEDS = 200;
const randSets = Array.from({ length: SEEDS }, (_, i) => randomTraces(i + 1, 20, 10));
const randOracle = lean.traces(randSets.flat());
const oracleFor = (i: number) => randOracle.slice(i * 20, (i + 1) * 20);

type Row = {
  id: string; origin: string; desc: string; typeRejected: boolean;
  randSeed1: boolean; randRate: number; exhLegal: number; exhAll: number; domain: number;
};
const rows: Row[] = [];
for (const m of mutants) {
  const mod = await import(path.join(MUT, `${m.id}.ts`));
  const R: Reducer = mod.reduceWs;
  let hits = 0;
  for (let i = 0; i < SEEDS; i++) if (diffTraces(R, randSets[i], oracleFor(i)) !== null) hits++;
  rows.push({
    id: m.id, origin: m.origin, desc: m.desc, typeRejected: typeRejected.has(m.id),
    randSeed1: diffTraces(R, randSets[0], oracleFor(0)) !== null,
    randRate: hits / SEEDS,
    exhLegal: diffEdges(R, legal).mismatches.length,
    exhAll: diffEdges(R, edges).mismatches.length,
    domain: diffEdges(R, domain).mismatches.length,
  });
}

console.log('\n[C2] TS 实现级：手工变异体（与模型级同名）');
console.log('  ' + 'mutant'.padEnd(30) + 'rand(seed1)  rand检出率  穷举合法48  穷举全部60  定义域192');
for (const r of rows.filter((r) => r.origin === 'hand')) {
  console.log('  ' + r.id.padEnd(30) + (r.randSeed1 ? 'X' : '.').padStart(6) + `${(r.randRate * 100).toFixed(0)}%`.padStart(12) +
    String(r.exhLegal).padStart(12) + String(r.exhAll).padStart(12) + String(r.domain).padStart(11));
}

const auto = rows.filter((r) => r.origin === 'auto');
const autoRun = auto.filter((r) => !r.typeRejected);
const pct = (n: number, d: number) => `${n}/${d} (${((n / d) * 100).toFixed(0)}%)`;
const killedR1 = autoRun.filter((r) => r.randSeed1).length;
const killedLegal = autoRun.filter((r) => r.exhLegal > 0).length;
const killedAll = autoRun.filter((r) => r.exhAll > 0).length;
const killedDom = autoRun.filter((r) => r.domain > 0).length;
console.log(`\n[C3] 自动 AST 变异体 ${auto.length} 个（其中 ${auto.length - autoRun.length} 个被 tsc 类型检查拦下，余 ${autoRun.length} 个进入测试）`);
console.log(`  原文随机 20×10（seed 1）检出   ${pct(killedR1, autoRun.length)}`);
console.log(`  原文随机 20×10（200 个种子平均检出率） ${((autoRun.reduce((a, r) => a + r.randRate, 0) / autoRun.length) * 100).toFixed(1)}%`);
console.log(`  穷举合法边 48 条               ${pct(killedLegal, autoRun.length)}`);
console.log(`  穷举全部可达边 60 条           ${pct(killedAll, autoRun.length)}`);
console.log(`  全定义域 192 组合              ${pct(killedDom, autoRun.length)}`);
const survAll = autoRun.filter((r) => r.exhAll === 0);
console.log(`  穷举全部可达边下存活 ${survAll.length} 个：`);
for (const r of survAll) console.log(`    ${r.id} ${r.desc}  [定义域差异 ${r.domain}]`);
const missedByRandom = autoRun.filter((r) => r.exhAll > 0 && !r.randSeed1);
console.log(`  被穷举检出但 seed-1 随机漏掉 ${missedByRandom.length} 个：`);
for (const r of missedByRandom) console.log(`    ${r.id} ${r.desc}  [200 种子检出率 ${(r.randRate * 100).toFixed(0)}%]`);

const handRow = (id: string) => rows.find((r) => r.id === id)!;
expect(handRow('m03_retry_boundary_gt').exhAll > 0 && handRow('m03_retry_boundary_gt').randRate < 0.05, '重试边界错误（>= → >）：穷举必检出，原文式随机几乎检不出');
expect(handRow('m11_disconnect_effect_order').exhAll === 0 && handRow('m11_disconnect_effect_order').domain > 0, '副作用顺序交换在可达状态上等价（只在不可达状态上有差异）');
expect(handRow('m12_timer_guarded').exhLegal === 0 && handRow('m12_timer_guarded').exhAll > 0, '加守卫版只在故障注入边上不同');
expect(auto.length === 75 && autoRun.length === 63 && killedR1 === 54 &&
  killedLegal === 58 && killedAll === 60 && killedDom === 62,
  'Reproduce the mutation counts for the pinned reducer and compiler');
expect(survAll.length === 3 && survAll.filter((r) => r.domain === 0).length === 1,
  'Three mutants agree on reachable edges and one agrees on the entire table');

save('c_mutation', { matrix, tsRows: rows, typeRejected: [...typeRejected], summary: {
  autoTotal: auto.length, autoRun: autoRun.length, killedRandSeed1: killedR1, killedLegal, killedAll, killedDomain: killedDom,
  survivorsAll: survAll.map((r) => `${r.id} ${r.desc}`),
} });
finish();
