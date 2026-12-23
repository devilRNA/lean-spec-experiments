# WebSocket · Lean 4 and TypeScript

[検証記録](../../docs/websocket-experiment.md) · [Experiment notes](../../docs/websocket-experiment.en.md) · [日本語](../../README.md) · [English](../../README.en.md) · [简体中文](../../README.zh-CN.md)

## Run from the repository root

Tested on macOS arm64 with Lean 4.37.1 via elan, Node.js 25.8.1, npm 11.11.0 and TypeScript 5.9.3. Lake uses the bundled Lean libraries. The npm lockfile pins the TypeScript tools. Node runs the TypeScript files directly.

```bash
cd experiments/websocket
npm ci --prefix ts --ignore-scripts --no-audit --no-fund
bash scripts/run_all.sh
```

The last suite binds an ephemeral port on `127.0.0.1`. It uses a local server and real timers. No external WebSocket service or AI account is required.

The script exits on a failed build, a stale table, a type error in the project or a failed regression check. It ends with `WebSocket checks passed.` The expected failure of [DesignBugV0.lean](lean/experiments/DesignBugV0.lean) is itself a test. The script checks for the specific unsolved goal `s.retryWaiting = false`.

| Run | What to look for |
|---|---|
| [A · Baseline](results/a_baseline.json) | The original disconnect fault, 21/22 branches at seed 1, and four simulated wrapper scenarios |
| [B · BFS and generation](results/b_exhaustive.json) | 10 states, 60 transitions, 22/22 branches, and zero mismatches after regenerating for a limit of 5 |
| [C · Mutations](results/c_mutation.json) | 60 of 63 type-correct generated mutants detected on reachable edges |
| [D · Loopback](results/d_real_network.json) | Five scenarios, including the expected stale timer with and without a guard |
| [Independent review](results/blind_review_eval.txt) | The three faulty variants the first suite missed |
| [Retry witness](results/retry-witness.txt) | Step 10 shows counter 3 and four automatic opens |

## Inspect one result

Run these commands from `experiments/websocket` after the full run.

```bash
lean/.lake/build/bin/wscore explore
lean/.lake/build/bin/wscore explore --max 5
lean/.lake/build/bin/wscore gen-ts --max 5
(cd lean && lake env lean ../review/RetryWitness.lean)
```

`gen-ts` writes to standard output. The checked-in [table](ts/src/generated/wsTable.ts) uses the default limit of 3. The limit-5 test writes a separate table under `ts/.mutants/`.

To inspect the environment check, feed a log with a timer event after disconnection to the reference model.

```bash
printf '%s\n' '[{"type":"connect"},{"type":"socketClosed"},{"type":"disconnect"},{"type":"retryTimerFired"}]' |
  lean/.lake/build/bin/wscore checklog
```

The result has `ok: false` and reports `noSpuriousTimer` at index 3. The [wrapper](ts/src/wrapper.ts) determines whether the timer is actually cancelled.

[Runner](scripts/run_all.sh) · [Lean theorem dependencies](results/axioms.txt) · [Branch measurement](ts/tools/branchcov.ts)
