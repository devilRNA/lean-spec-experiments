# What does a WebSocket retry limit guarantee?

[Overview](../README.en.md) · [日本語](websocket-experiment.md) · [Run the experiment](../experiments/websocket/README.md)

## Define success before counting failures

The client in [Yokomoto’s article](https://www.m3tech.blog/entry/2026/12/21/230026) sends `hello` on opening a socket and becomes ready on `helloAck`. It waits one second after an unexpected close, retries up to three times and stops on a user disconnect.

I used the article’s `disconnect` rule and reconstructed the other five transitions from its imperative TypeScript example. In the [Lean model](../experiments/websocket/lean/WsCore/Model.lean), `connected` means a current socket exists. It can be true while `ready` is false.

| Event | Reference behavior |
|---|---|
| `connect` | Ignore if connected. Otherwise cancel a pending retry, reset the counter and open a new socket. |
| `socketOpened` | Send `hello` on the current socket. |
| `helloAck` | If connected, enter the ready state and reset the counter. |
| `socketClosed` | Ignore if disconnected. At the limit, stop. Otherwise increment the counter and schedule a retry. |
| `retryTimerFired` | Open a socket without resetting the counter. The baseline assumes the timer was pending. |
| `disconnect` | Release the socket and timer, then reset all four state fields. |

## Why 60 transitions suffice

Three booleans and a counter in 0–3 give 32 representable states. Of these, 16 satisfy [`Inv`](../experiments/websocket/lean/WsCore/Spec.lean) and 10 are reachable. BFS records a shortest path to each. The TypeScript tests also replay each path to verify that they reach the same state.

[`reach_closed` and `edge_agreement_implies_trace_agreement`](../experiments/websocket/lean/WsCore/Explore.lean) explain the test design. Every event takes a reachable state to another reachable state. If a pure, deterministic reducer agrees with the model on next state and ordered effects on each edge, induction gives the same final state and effects for every finite trace. The [differential tests](../experiments/websocket/ts/test/b_exhaustive.ts) check the TypeScript implementation against that premise.

The 12 fault inputs are `helloAck` in five disconnected states and `retryTimerFired` in seven states with no pending timer. A guarded implementation ignores the latter. All seven differences are intentional and lie outside the contract.

## Measuring coverage and checking the generator

The [coverage tool](../experiments/websocket/ts/tools/branchcov.ts) enumerates branches from the TypeScript syntax tree and maps V8 execution counts to them. A shortest path to the give-up branch has eight events.

```text
connect
socketClosed → retryTimerFired
socketClosed → retryTimerFired
socketClosed → retryTimerFired
socketClosed
```

With independent uniform draws from the six events, the probability of hitting that branch at least once in 20 traces of length 10 is about **0.038%**. I propagated the probability of still missing the branch through the transition graph. The [empirical check](../experiments/websocket/results/b_exhaustive.json) recorded zero hits across seeds 1–1000.

I generated 75 mutations of the handwritten reducer’s syntax tree. The compiler rejected 12. For the remaining 63 I counted how often each test suite distinguished a variant from the reference.

| Inputs | [Detected mutations](../experiments/websocket/results/c_mutation.json) |
|---|---:|
| 200 random events, seed 1 | 54/63 |
| 48 in-contract transitions | 58/63 |
| 60 reachable transitions | 60/63 |
| All 192 combinations | 62/63 |

Two survivors omit resetting `ready` or `retryWaiting` on giving up. Both flags are already false when that branch is reached. The third changes `>=` to `===`, equivalent while the counter stays within the limit.

The [lookup function](../experiments/websocket/ts/src/reducerGen.ts) checks bounds, looks up a row and decodes it. For limit 3 I compared all 192 combinations with direct Lean evaluation. For limit 5 I compared the 84 reachable transitions in the 288-row table. The unchanged handwritten version disagreed on `socketClosed` at counts 3 and 4.

## Two implementations that passed the initial checks

**Resetting too early.** Lean proves that [`bugResetOnOpen`](../experiments/websocket/lean/WsCore/BlindReview.lean) satisfies all four original properties. My server-down test exercised repeated connection failures. It never delivered `socketOpened`, so the premature reset never fired.

The independent review model tracks the actual socket phase, pending timers, user stops and automatic `openSocket` commands. Acknowledgement, explicit disconnect or a user request that opens a fresh socket ends a run of failures. The `cl_retry_bound` monitor counts automatic opens within each run. In the [ten-event witness](../experiments/websocket/results/retry-witness.txt), a single early reset at step 4 is enough.

**Omitting cancellation.** [`reduceWsNoCancel`](../experiments/websocket/lean/WsCore/SpecExt.lean) resets all four fields on disconnect but drops `cancelRetry`. Assuming `noSpuriousTimer` rules out precisely the symptom this creates, a timer firing while no retry is expected. A separate resource model tracks actual timers independently of those fields.

| [Loopback observations](../experiments/websocket/results/d_real_network.json) | Timers after disconnect | Late event | Reopens |
|---|---:|---|---:|
| Normal handling | 0 | No | 0 |
| Wrapper loses the timer handle | 1 | Yes | 1 |
| Same fault, guarded reducer | 1 | Yes | 0 |

The event log first shows the violation at index 5. The resource mismatch is visible at `disconnect`, index 4. Recording whether the reducer issued `cancelRetry` at that point distinguishes an omitted command from a wrapper that failed to execute it. The loopback test uses a real WebSocket and 100 ms timers. The model abstracts away timing precision and browser callback ordering.

## Independent review

The reviewer received the three requirements, baseline model, original properties and finite-domain helpers. The added properties and mutants were withheld. In [cross-evaluation](../experiments/websocket/results/blind_review_eval.txt) the reviewer’s nine checks detected nine of ten seeded faults. An original check caught the remaining one. In the reverse direction my suite missed early readiness, a missing `hello` and the premature counter reset.

My bounded disconnect checks explore up to six events. The reviewer’s closed-loop search allows 14. Some finite checks use `native_decide` and therefore trust the Lean compiler. The [axiom report](../experiments/websocket/results/axioms.txt) lists dependencies for selected theorems.
