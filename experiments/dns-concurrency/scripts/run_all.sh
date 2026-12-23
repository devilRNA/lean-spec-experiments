#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
out="$PWD/results"
mkdir -p "$out"
cd lean
echo "Building the DNS model, checker and proofs"
lake build -q
lake env lean scripts/axioms.lean > "$out/axioms.txt"
if grep -q sorryAx "$out/axioms.txt"; then
  echo "Unexpected sorryAx in the checked theorems" >&2
  exit 1
fi
lake env lean scripts/replay.lean | tee "$out/replay.txt"
checker=.lake/build/bin/dnscheck
echo "Checking 12 designs across 10 parameter sets"
"$checker" summary > "$out/summary.md"
"$checker" matrix > "$out/matrix.md"
"$checker" ksweep > "$out/ksweep.md"

# A counterexample returns 1. A satisfied property returns 0, a usage error 2.
run_case() {
  local expected=$1 status=0
  shift
  "$checker" "$@" || status=$?
  if [[ "$status" != "$expected" ]]; then
    echo "Unexpected exit $status for $* (expected $expected)" >&2
    exit 1
  fi
}

{
  for prop in resolvable emptyHeal heal monotone; do
    run_case 1 trace base 1 2 4 1 "$prop"
  done
  run_case 1 trace recheck 1 2 4 1 resolvable
  run_case 1 trace lease 1 2 4 1 resolvable
  run_case 1 trace refcheck 1 2 4 1 noDangling
  run_case 1 trace lockNoExpiry 1 2 4 1 healStall
  run_case 1 trace base 2 2 4 1 resolvable
  run_case 0 trace base 1 2 5 1 emptyHealNew
  run_case 1 trace baseReplace 1 2 5 1 emptyHealNew
  run_case 1 trace baseActive 1 2 5 1 emptyHealNew
} > "$out/traces.txt"
run_case 1 mermaid base 1 2 4 1 emptyHeal > "$out/cex_base_stuck.mmd"
run_case 1 mermaid base 1 2 4 1 resolvable > "$out/cex_base_empty.mmd"
python3 ../scripts/check_expect.py "$out/summary.md"
echo "DNS reference checks passed."
