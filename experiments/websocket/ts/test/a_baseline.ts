// 阶段 A：复现原文的四个案例（设计 Bug / 实现偏差 / 环境前提被破坏 / 测试盲区）
import { spawnSync } from 'node:child_process';
import path from 'node:path';
import { lean, ROOT } from '../src/leanBridge.ts';
import { VARIANTS } from '../src/variants.ts';
import { Sim } from '../src/sim.ts';
import { WsClient } from '../src/wrapper.ts';
import type { Reducer } from '../src/types.ts';
import type { WrapperFaults } from '../src/wrapper.ts';
import { measureBranches } from '../tools/branchcov.ts';
import { diffTraces, expect, finish, fmtState, randomTraces, save, SRC } from './util.ts';

const SEED = Number(process.env.SEED ?? 1);
const RUNS = 20;
const STEPS = 10;
const out: Record<string, unknown> = {};

// ── 案例 1：设计 Bug —— Lean 证明失败 ────────────────────────────────
console.log('\n[A1] 设计 Bug：在原文 Bug 版模型上证明 disconnect_stops_all');
{
  const r = spawnSync('lake', ['env', 'lean', 'experiments/DesignBugV0.lean'], {
    cwd: path.join(ROOT, 'lean'),
    encoding: 'utf8',
  });
  const msg = (r.stdout + r.stderr).trim();
  console.log('  ' + msg.split('\n').join('\n  '));
  const failed = r.status !== 0 && msg.includes('unsolved goals') && msg.includes('s.retryWaiting = false');
  expect(failed, '证明失败，未解决目标是 s.retryWaiting = false（与原文一致）');
  out.A1 = { proofFailsOnV0: failed, leanMessage: msg };
}

// ── 案例 2：实现偏差 —— 随机差分测试 ───────────────────────────────
console.log(`\n[A2] 实现偏差：原文式随机差分（${RUNS} 条 × ${STEPS} 步, seed=${SEED}）`);
const traces = randomTraces(SEED, RUNS, STEPS);
const oracle = lean.traces(traces);
{
  const mm = diffTraces(VARIANTS.v0, traces, oracle);
  if (mm) {
    console.log(`  TS(v0) 与 Lean 不一致：trace #${mm.trace} step #${mm.step} event=${mm.event}`);
    console.log(`    expected ${fmtState(mm.expected.state)} ${JSON.stringify(mm.expected.effects)}`);
    console.log(`    actual   ${'state' in mm.actual ? fmtState(mm.actual.state) + ' ' + JSON.stringify(mm.actual.effects) : mm.actual.error}`);
  }
  expect(mm !== null, 'TS 保留原 Bug（v0）时，差分测试检出不一致');
  const ok = diffTraces(VARIANTS.fixed, traces, oracle);
  expect(ok === null, `TS 修正后 PASS (runs=${RUNS}, steps=${RUNS * STEPS})`);
  out.A2 = { seed: SEED, v0Mismatch: mm, fixedPass: ok === null };
}

// ── 案例 4：测试盲区 —— 随机差分的分支覆盖率 ───────────────────────
console.log('\n[A4] 测试盲区：随机差分测试下手写 Reducer 的分支覆盖率');
{
  const rep = await measureBranches<{ reduceWs: Reducer }>(path.join(SRC, 'reducer.ts'), (m) => {
    if (diffTraces(m.reduceWs, traces, oracle) !== null) throw new Error('unexpected mismatch');
  });
  console.log(`  reducer.ts: ${rep.covered}/${rep.total} branches covered`);
  for (const u of rep.uncovered) console.log(`  [WARN] uncovered: reducer.ts:${u.line} ${u.kind} ${u.label}`);
  const missesGiveUp = rep.uncovered.some((u) => u.kind === 'if-then' && u.label.includes('MAX_RETRIES'));
  expect(rep.covered === 21 && rep.total === 22 && missesGiveUp, '随机测试没有覆盖“达到重试上限后放弃”的分支（与原文一致）');
  out.A4 = rep;
}

// ── 案例 3：环境前提被破坏 —— Wrapper 丢失计时器句柄 ────────────────
console.log('\n[A3] 环境前提：断线 → 预约重连 → 用户 disconnect → 1 秒后');

type ScenarioResult = {
  reducer: string;
  faults: WrapperFaults;
  log: { type: string }[];
  leanCheck: ReturnType<typeof lean.checkLog>;
  leanCheckAsOwnModel: ReturnType<typeof lean.checkLog>;
  opensAfterDisconnect: number;
  firstIncoherence: { index: number; event: string; detail: string } | null;
  finalState: unknown;
};

function scenario(name: string, faults: WrapperFaults): ScenarioResult {
  const sim = new Sim();
  let userOff = false;
  let opensAfterDisconnect = 0;
  let firstIncoherence: ScenarioResult['firstIncoherence'] = null;
  const client = new WsClient(VARIANTS[name], sim.transport, sim.clock, {
    faults,
    onStep: (rec) => {
      // 运行时资源一致性监控（对应 Lean 的 N2 资源一致性）
      const sockets = sim.heldSockets();
      const timers = sim.pendingTimers();
      const wantS = rec.after.connected ? 1 : 0;
      const wantT = rec.after.retryWaiting ? 1 : 0;
      if (!firstIncoherence && (sockets !== wantS || timers !== wantT)) {
        firstIncoherence = {
          index: client.log.length - 1,
          event: rec.event,
          detail: `sockets=${sockets} (expected ${wantS}) timers=${timers} (expected ${wantT})`,
        };
      }
      if (userOff && rec.effects.includes('openSocket')) opensAfterDisconnect++;
    },
  });
  client.connect();
  sim.settle(); // open → hello → helloAck
  sim.dropAll(); // 服务端意外断开
  sim.settle(); // socketClosed → scheduleRetry
  userOff = true;
  client.disconnect(); // 等待重连期间用户主动断开
  sim.advance(1500);
  const leanCheck = lean.checkLog(client.log); // 以修正后的模型重放
  const leanCheckAsOwnModel = lean.checkLog(client.log, name); // 以“实现所依据的模型”重放
  return {
    reducer: name,
    faults,
    log: client.log,
    leanCheck,
    leanCheckAsOwnModel,
    opensAfterDisconnect,
    firstIncoherence,
    finalState: client.state,
  };
}

const cases: [string, WrapperFaults, string][] = [
  ['fixed', {}, '修正版 Reducer + 正常 Wrapper'],
  ['fixed', { loseTimerHandle: true }, '修正版 Reducer + Wrapper 丢失计时器句柄'],
  ['guarded', { loseTimerHandle: true }, '加守卫 Reducer + Wrapper 丢失计时器句柄'],
  ['v0', {}, '原 Bug 版 Reducer + 正常 Wrapper'],
];
const A3: ScenarioResult[] = [];
for (const [name, faults, label] of cases) {
  const r = scenario(name, faults);
  A3.push(r);
  console.log(`  · ${label}`);
  console.log(`      日志: ${r.log.map((e) => e.type).join(' → ')}`);
  console.log(
    `      Lean 日志检查（修正模型）: ${r.leanCheck.ok ? 'OK' : r.leanCheck.violations.map((v) => `#${v.index} ${v.event} violates ${v.violated.join(',')}`).join('; ')}`,
  );
  if (name !== 'fixed') console.log(`      Lean 日志检查（${name} 模型）: ${r.leanCheckAsOwnModel.ok ? 'OK' : r.leanCheckAsOwnModel.violations.map((v) => `#${v.index} ${v.event} violates ${v.violated.join(',')}`).join('; ')}`);
  console.log(`      运行时资源监控: ${r.firstIncoherence ? `#${r.firstIncoherence.index} ${r.firstIncoherence.event} 后 ${r.firstIncoherence.detail}` : '一致'}`);
  console.log(`      业务后果（disconnect 后又 openSocket）: ${r.opensAfterDisconnect} 次`);
}
expect(A3[0].leanCheck.ok && A3[0].opensAfterDisconnect === 0 && !A3[0].firstIncoherence, '正常 Wrapper：日志满足前提、无重连、资源一致');
expect(
  !A3[1].leanCheck.ok && A3[1].leanCheck.violations[0].violated.includes('noSpuriousTimer') && A3[1].opensAfterDisconnect > 0,
  '丢失句柄：Lean 日志检查发现 noSpuriousTimer 被违反，且确实发生了断开后重连',
);
expect(A3[1].firstIncoherence?.event === 'disconnect', '资源监控在 disconnect 当步就发现计时器残留（早于日志检查）');
expect(!A3[2].leanCheck.ok && A3[2].opensAfterDisconnect === 0, '加守卫后：前提仍被违反（事件照样到达），但业务上不再重连');
expect(
  A3[3].leanCheckAsOwnModel.ok && A3[3].opensAfterDisconnect > 0,
  '原 Bug 版：若 Lean 模型本身也是 Bug 版，日志重放全部 OK 却发生重连 —— 日志检查发现不了设计 Bug',
);
expect(
  !A3[3].leanCheck.ok && !A3[3].firstIncoherence,
  '以修正模型重放会报 noSpuriousTimer，但资源监控“一致” —— 根因在实现而非环境（与丢失句柄案例的指纹不同）',
);
out.A3 = A3;

save('a_baseline', out);
finish();
