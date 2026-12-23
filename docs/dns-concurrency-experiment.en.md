# When DNS updates race with cleanup

[Overview](../README.en.md) · [日本語](dns-concurrency-experiment.md) · [Run the experiment](../experiments/dns-concurrency/README.md)

## Two models of the same workflow

I used a client-visible requirement. Every lookup should return a backend at every point during an update. A record holds the version of the plan that supplied it. An empty record represents failed resolution. This abstraction omits caching and propagation time.

The original experiment saved the search results before comparing them with the [AWS incident report](https://aws.amazon.com/message/101925/). The comparison prompted two new hypotheses about recovery. This repository packages both phases together.

| Choice | [Lean reference model](../experiments/dns-concurrency/lean/Dns/Model.lean) | [Python review model](../experiments/dns-concurrency/blind/model/dirmodel.py) |
|---|---|---|
| Context | Known DNS incident and workflow | Directory-publishing workflow with renamed entities and no incident link |
| Main witness | One endpoint, two workers, v1–v4 | Two entries, two workers, v0–v3 |
| Completion marker | Last finisher overwrites it | Maximum completed version |
| Delete old version `u` after applying `v` | `u + K < v`, one plan per step | `u + G ≤ v`, batch cleanup |
| Default threshold | `K = 1` | `G = 2` |

Both defaults remove plans at least two generations behind. Workers check freshness once when selecting a plan. Each endpoint write is atomic. Arbitrary interleavings represent delays between operations.

The reviewer worked in a separate context. The scenario retained clues about the initial check, delays and deletion of matching records. The agent could also have recognized a public incident. This setup measures reconstruction given those clues.

## Ten steps to an empty endpoint

Here is the [shortest BFS trace in the reference configuration](../experiments/dns-concurrency/results/traces.txt). Both the record and the completion marker start at v1.

| Steps | Operation | Record | Marker |
|---|---|---|---|
| 1–2 | Generate v2. A passes the check, then stalls. | v1 | v1 |
| 3–5 | Generate v3 and v4. B selects v4. | v1 | v1 |
| 6 | B writes v4. | v4 | v1 |
| 7 | A writes v2. | **v2** | v1 |
| 8 | B records completion. | v2 | v4 |
| 9 | B deletes v1. | v2 | v4 |
| 10 | B deletes v2 and matching records. | **Empty** | v4 |

Rechecking the marker in step 7 still sees v1, so v2 passes. The decisive value is **v4 on the endpoint itself**.

[`initial_spec_holds`](../experiments/dns-concurrency/lean/Dns/Proofs.lean) proves that every design in the reference model satisfies the freshness check at selection and the age rule at deletion. Even the failing run obeys both rules.

## Thirteen steps that satisfy the initial specification

The Python checker’s [`find_spec_gap`](../experiments/dns-concurrency/blind/model/dirmodel.py) discards transitions that violate I1–I4 and checks the I5 goal at a terminal state.

| Check | Requirement |
|---|---|
| I1 | The completion marker never decreases. |
| I2 | The latest plan and the plan named by the marker remain stored. |
| I3 | A write changes at most one entry and installs a nonempty record from the worker’s plan. |
| I4 | All entries are nonempty at each completion checkpoint. |
| I5 | The marker can reach the final version. The witness reaches it at the terminal state. |

At steps 6–9 in the [trace](../experiments/dns-concurrency/results/directory-trace.txt), E0 overwrites both of E1’s v3 writes with v1. Both entries still contain v1 at the completion checks in steps 10 and 12. In step 13, E1 deletes v1. Both entries vanish. I4 checks the service one step too early.

## Which fixes work, and under what assumptions?

The `Parallel` column in the [results](../experiments/dns-concurrency/results/summary.md) asks whether some reachable state enables successful writes by two distinct workers. This is a concurrency criterion. It says nothing about throughput.

| Design | Observation |
|---|---|
| `recheck` | Comparing with the completion marker inside the transaction still permits the 10-step failure. |
| `refcheck` | Checking for references at deletion keeps records nonempty. A delayed write can still install a reference to an already deleted plan. |
| `lease` / `leaseFenced` | An expired holder can empty the endpoint in 11 steps. Checking ownership at every operation serializes writes in this model. |
| `lockNoExpiry` | Generation and lock acquisition take two steps. If the owner then stalls, no other worker can finish the update. |
| `cas` | A single transaction compares the endpoint version and writes a newer value. Parallel writes remain possible. The completion marker itself can still regress. |

The proofs `cas_monotone`, `cas_resolvable` and `cas_noDangling` cover arbitrary sizes of the reference model. For each worker applying version *v*, every endpoint it has already visited stays at or above *v*. This covers all endpoints by cleanup time. Deleting plans older than *v* cannot remove an active record.

**The cleanup reference matters.** The review model tried three marker policies and two choices each for plan selection, cleanup reference, cleanup scope and cleanup granularity. In [24 of 48 interpretations](../experiments/dns-concurrency/blind/model/check_expectations.py), cleanup used the newest generated version. A conditional write alone then allowed an empty entry. Adding atomic protection for active records eliminated that failure across all 48 bounded searches.

The review model’s [Lean proof](../experiments/dns-concurrency/blind/lean/DirRace.lean) assumes cleanup relative to the worker’s own plan and `G ≥ 1`. The counterexamples `cas_latestRef_unsafe` and `cas_G0_unsafe` show what happens when each assumption is dropped.

## Can a later plan repair the damage?

The first empty record and a permanent failure are different outcomes. In an [11-step schedule](../experiments/dns-concurrency/results/cex_base_stuck.mmd), A marks completion first. With no plan after v4, the reference model has no enabled action left.

I raised the bound to v5 and [tried a new update after the original ten steps](../experiments/dns-concurrency/lean/scripts/replay.lean). In a [separate replay](../experiments/dns-concurrency/blind/model/replay_gap.py), allowing v4 after step 13 also restores both directory entries. These are examples of possible recovery.

| Assumption | [Reference model with v5 available](../experiments/dns-concurrency/results/replay.txt) |
|---|---|
| `base` allows direct writes to empty records. | B writes v5. |
| `baseReplace` requires a live plan to construct a replacement. | The write is blocked. `replace_empty_forever` proves that e0 stays empty on every continuation once empty. |
| `baseActive` requires a live plan at e0 to start an update. | The worker cannot select the new plan. |

AWS reported that later updates were blocked and operators intervened. The last two rows are distinct hypotheses consistent with that observation.

The [checker](../experiments/dns-concurrency/lean/Dns/Check.lean) works backwards from states where every endpoint has the latest version. `emptyHeal` forbids new plans. `emptyHealNew` permits generation from empty states with space left under the version bound. A successful check establishes the existence of a recovery path. An arbitrary scheduler could still delay it indefinitely.
