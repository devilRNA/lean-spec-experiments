# Finding gaps in specifications with Lean and AI

[日本語](README.md) · **English** · [简体中文](README.zh-CN.md)　｜　[Run WebSocket](experiments/websocket/README.md) · [Run DNS](experiments/dns-concurrency/README.md)

The requirement was “at most three consecutive retries.” I proved in Lean that `retryCount ≤ 3` held for a faulty implementation. It still issued the command for **retry number four**.

In [Yokomoto’s M3 Tech Blog article](https://www.m3tech.blog/entry/2026/12/21/230026), a WebSocket connection manager goes through three checks. Lean verifies the design, differential tests compare it with TypeScript, and runtime logs test assumptions about the environment.

```mermaid
flowchart LR
    L["Lean proofs"] --> D["Lean vs. TypeScript"]
    D --> R["Replay runtime logs"]
```

I reconstructed the WebSocket connection manager and worked through three questions with AI agents. The fourth retry came from a deliberately faulty implementation (a mutant) built to expose gaps in the specification in the third experiment.

I then applied the same approach to the October 2025 Amazon DynamoDB DNS incident. Could it uncover missing requirements when several workers update the same records concurrently?

## 1. Can I test every transition?

The article’s random tests missed the branch that stops retrying. I used breadth-first search (BFS) to find every reachable state and tried all six events in each.

**10 reachable states gave me 60 tests.** Of those, 48 respect the model’s environment assumptions. The other 12 inject faults, such as delivering `helloAck` to a disconnected client.

| Input to the handwritten TypeScript reducer | Branches hit | Retry limit reached? |
|---|---:|---|
| 20 random traces of 10 events, seed 1 | 21/22 | No |
| 48 transitions within the contract | 21/22 | Yes |
| All 60 transitions, including faults | **22/22** | Yes |

The article reported 20/21 on a different implementation. My [random tests](experiments/websocket/results/a_baseline.json) and [in-contract tests](experiments/websocket/results/b_exhaustive.json) both scored 21/22. The latter missed a different branch, the guard against acknowledgements while disconnected.

For a deterministic, pure reducer, agreement on next state and ordered effects on those 60 transitions implies agreement on every finite event sequence. I [proved that implication in Lean](experiments/websocket/lean/WsCore/Explore.lean).

## 2. Can the model supply the implementation too?

Lean already computes the next state and actions for each test. I exported a [transition table](experiments/websocket/ts/src/generated/wsTable.ts) for TypeScript covering the full input domain, including unreachable states.

```mermaid
flowchart TD
    R["Lean reducer"] -->|BFS| S["10 reachable states"]
    S -->|6 events each| T["60 transition tests"]
    R -->|All 32 states| G["192 table rows"]
    G --> I["TypeScript lookup"]
    T --> C["Compare state and effects"]
    I --> C
```

Raising the limit **from three retries to five** grew the table from 192 to 288 rows. The regenerated reducer matched Lean on all 84 reachable transitions. The unchanged handwritten version disagreed twice about whether to retry after a close.

Generation covers the pure reducer core. I tested the wrapper that operates the sockets and timers with runtime logs and a local WebSocket server.

## 3. Does the proof capture what the user expects?

Adding nine checks to the original four caught all ten faults in my test set. I asked another AI agent to review the specification without seeing the added checks or the faulty examples. **Three of its 13 faulty variants passed all my checks.**

One reset the counter when the socket opened. If the connection dropped before `helloAck`, the client got three more attempts without completing the handshake.

| [Selected steps from the counterexample](experiments/websocket/results/retry-witness.txt) | `retryCount` | Automatic opens |
|---|---:|---:|
| 3 · First retry | 1 | 1 |
| 4 · Socket opens, no acknowledgement yet | 0 | 1 |
| 8 · Third retry | 2 | 3 |
| 10 · Fourth retry | **3** | **4** |

A run of failures ends when the handshake succeeds, the user disconnects, or the user starts a fresh connection. The reviewer’s monitor counts automatic `openSocket` commands independently of the reducer’s counter.

[WebSocket experiment](docs/websocket-experiment.en.md) · [Review properties and counterexamples](experiments/websocket/lean/WsCore/BlindReview.lean)

## What changes when several workers update DNS?

Could an AI agent derive useful checks from a workflow and a service goal? I took the October 2025 Amazon DynamoDB DNS incident and asked what it takes to keep every endpoint resolvable.

```mermaid
flowchart TD
    P["DNS Planner"] --> V["Versioned plans"]
    V --> A["Enactor A"]
    V --> B["Enactor B"]
    A -->|Write| D["DNS endpoints"]
    B -->|Write| D
    A --> C["Cleanup after completion"]
    B --> C
    C -->|Delete old plans| V
    C -->|Remove matching records| D
```

Several Enactors apply versioned plans from the Planner. Each checks its plan once at the start, writes one endpoint at a time, then removes old plans and their associated records.

The Lean reference model was built with knowledge of the incident. A separate agent built a Python model from a renamed directory-publishing scenario. I saved both results before consulting the [AWS incident report](https://aws.amazon.com/message/101925/). The scenario contained architectural clues, and the agent may have recognized the incident.

### The records were there at the completion check

In **10 steps**, a delayed write from A overwrote B’s update, then B deleted the old plan and the active record with it. This matches the race AWS described. The diagram uses model version numbers and shows a proposed fix in the second branch.

```mermaid
sequenceDiagram
    participant A as Slow A
    participant D as Endpoint
    participant B as Fast B
    Note over A: Picks v2
    Note over A,B: Planner produces v3 and v4
    Note over B: Picks v4
    B->>D: Write v4
    alt Unconditional write
        A->>D: Overwrite with v2
        B->>D: Finish v4, delete v1 then v2
        Note over D: Empty
    else Atomic version check
        A->>D: Try v2
        D-->>A: Skip, already at v4
        B->>D: Finish v4, delete v1 then v2
        Note over D: Still v4
    end
```

The Python model found a [13-step run satisfying all five initial checks](experiments/dns-concurrency/results/directory-trace.txt). Both records were present at the completion check in step 12. Cleanup removed both in step 13. **Clients can query immediately after cleanup, too.**

| Change | Result in the reference model |
|---|---|
| Recheck the completion marker at write time | The marker still lags. The same 10 steps empty the endpoint. |
| Protect referenced plans during cleanup | Records stay nonempty, but versions can regress. |
| Take a global lock with no expiry | Writes serialize. A stalled owner can block every other worker. |
| Compare and write the endpoint version atomically | Workers can still write concurrently. Versions never regress. |

Once a worker finishes applying version *v*, every endpoint holds at least *v*. Atomic conditional writes preserve that lower bound. Cleanup relative to *v* can safely remove older plans. The [Lean proofs](experiments/dns-concurrency/lean/Dns/Proofs.lean) cover arbitrary sizes of this model.

### Both models got recovery wrong

The biggest surprise came after the race. Both models allowed the next plan to repopulate an empty record. In the incident, subsequent updates failed and operators had to intervene.

```mermaid
flowchart TD
    E["Empty endpoint"] --> M["Both initial models"]
    E --> A["AWS incident"]
    M -->|A new plan can write| R["Recovery possible"]
    A -->|Later updates blocked| H["Manual repair"]
```

Both models allowed writes to empty records. Requiring a live plan before replacement [blocked the next update](experiments/dns-concurrency/results/replay.txt). This is one possible explanation. AWS did not specify which internal condition prevented recovery.

[DNS experiment](docs/dns-concurrency-experiment.en.md) · [Results for 12 designs](experiments/dns-concurrency/results/summary.md)

## What I would ask before the next proof

One small model can supply tests and part of the implementation. With AI helping me try counterexamples quickly, I had more time for two questions. What counts as a successful reconnect? Can the real system write to an empty record?

I can now see why Yokomoto went back to the runtime logs. A proof can use a mistaken assumption just as readily as a correct one.

**AI assistance**　I chose the questions, planned the experiments and led the interpretation of the results. AI agents helped with modeling, implementation, tests, proofs, specification review and documentation.
