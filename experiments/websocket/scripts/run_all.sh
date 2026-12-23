#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p results

echo "Building the Lean reducer, proofs and review model"
(cd lean && lake build -q WsCore wscore WsCore.BlindReview)
(cd lean && lake env lean scripts/axioms.lean) > results/axioms.txt
if grep -q sorryAx results/axioms.txt; then
  echo "Unexpected sorryAx in the checked theorems" >&2
  exit 1
fi

echo "Comparing the committed table with fresh Lean output"
table=$(mktemp)
trap 'rm -f "$table"' EXIT
lean/.lake/build/bin/wscore gen-ts > "$table"
diff -u ts/src/generated/wsTable.ts "$table"
(cd ts && npm run typecheck)

for suite in a_baseline b_exhaustive c_mutation d_real_network; do
  echo "Running $suite"
  (cd ts && node "test/$suite.ts") > "results/$suite.log" || {
    cat "results/$suite.log" >&2
    exit 1
  }
done

(cd lean && lake env lean ../review/EvalBlind.lean) > results/blind_review_eval.txt
(cd lean && lake env lean ../review/RetryWitness.lean) | tee results/retry-witness.txt
echo "WebSocket checks passed. See results/ for coverage, mutations and loopback logs."
