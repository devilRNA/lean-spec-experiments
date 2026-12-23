// 分支覆盖率：执行计数来自 V8 精确覆盖率（原文同款 node:inspector），
// 分支“分母”由 TypeScript AST 静态枚举，避免 V8 合并同计数区间导致分母随执行变化。
// Node 的类型剥离（type stripping）用空白替换类型标注，源码偏移不变，因此可以直接对应。
import { basename } from 'node:path';
import { Session } from 'node:inspector/promises';
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';
import ts from 'typescript';

export type Arm = { line: number; kind: string; label: string; count: number };
export type BranchReport = { file: string; total: number; covered: number; arms: Arm[]; uncovered: Arm[] };

type Range = { startOffset: number; endOffset: number; count: number };
let loadSeq = 0;

/** 以全新模块实例加载 `file`，在覆盖率开启状态下执行 `run(mod)`，返回分支覆盖报告 */
export async function measureBranches<T>(file: string, run: (mod: T) => unknown | Promise<unknown>): Promise<BranchReport> {
  const session = new Session();
  session.connect();
  await session.post('Profiler.enable');
  await session.post('Profiler.startPreciseCoverage', { callCount: true, detailed: true });
  const url = `${pathToFileURL(file).href}?cov=${++loadSeq}`;
  const mod = (await import(url)) as T;
  await run(mod);
  const { result } = await session.post('Profiler.takePreciseCoverage');
  await session.post('Profiler.stopPreciseCoverage');
  await session.post('Profiler.disable');
  session.disconnect();
  const script = result.find((r) => r.url === url);
  if (!script) throw new Error(`no coverage for ${url}`);
  const ranges: Range[] = script.functions.flatMap((f) => f.ranges);
  return analyze(file, ranges);
}

function countAt(ranges: Range[], off: number): number {
  let best: Range | undefined;
  for (const r of ranges) {
    if (r.startOffset <= off && off < r.endOffset) {
      if (!best || r.endOffset - r.startOffset <= best.endOffset - best.startOffset) best = r;
    }
  }
  return best ? best.count : 0;
}

export function enumerateArms(file: string): { line: number; kind: string; label: string; at: number; minus?: number }[] {
  const src = readFileSync(file, 'utf8');
  const sf = ts.createSourceFile(file, src, ts.ScriptTarget.Latest, true);
  const arms: { line: number; kind: string; label: string; at: number; minus?: number }[] = [];
  const line = (n: ts.Node) => sf.getLineAndCharacterOfPosition(n.getStart(sf)).line + 1;
  const text = (n: ts.Node) => n.getText(sf).replace(/\s+/g, ' ').slice(0, 60);
  const visit = (n: ts.Node) => {
    if (ts.isIfStatement(n)) {
      arms.push({ line: line(n), kind: 'if-then', label: `if (${text(n.expression)})`, at: n.thenStatement.getStart(sf) });
      if (n.elseStatement) {
        arms.push({ line: line(n), kind: 'if-else', label: `else of (${text(n.expression)})`, at: n.elseStatement.getStart(sf) });
      } else {
        // 隐式 else：到达 if 的次数 - 进入 then 的次数
        arms.push({
          line: line(n),
          kind: 'if-implicit-else',
          label: `not (${text(n.expression)})`,
          at: n.getStart(sf),
          minus: n.thenStatement.getStart(sf),
        });
      }
    } else if (ts.isConditionalExpression(n)) {
      arms.push({ line: line(n), kind: 'cond-true', label: `${text(n.condition)} ?`, at: n.whenTrue.getStart(sf) });
      arms.push({ line: line(n), kind: 'cond-false', label: `${text(n.condition)} :`, at: n.whenFalse.getStart(sf) });
    } else if (ts.isCaseClause(n) || ts.isDefaultClause(n)) {
      const first = n.statements[0];
      arms.push({
        line: line(n),
        kind: 'case',
        label: ts.isCaseClause(n) ? `case ${text(n.expression)}` : 'default',
        at: (first ?? n).getStart(sf),
      });
    } else if (
      ts.isBinaryExpression(n) &&
      [ts.SyntaxKind.AmpersandAmpersandToken, ts.SyntaxKind.BarBarToken, ts.SyntaxKind.QuestionQuestionToken].includes(
        n.operatorToken.kind,
      )
    ) {
      arms.push({ line: line(n), kind: 'logic-right', label: text(n), at: n.right.getStart(sf) });
      arms.push({ line: line(n), kind: 'logic-short', label: text(n), at: n.left.getStart(sf), minus: n.right.getStart(sf) });
    }
    ts.forEachChild(n, visit);
  };
  visit(sf);
  return arms;
}

function analyze(file: string, ranges: Range[]): BranchReport {
  const arms: Arm[] = enumerateArms(file).map((a) => ({
    line: a.line,
    kind: a.kind,
    label: a.label,
    count: countAt(ranges, a.at) - (a.minus !== undefined ? countAt(ranges, a.minus) : 0),
  }));
  const uncovered = arms.filter((a) => a.count <= 0);
  return { file: basename(file), total: arms.length, covered: arms.length - uncovered.length, arms, uncovered };
}
