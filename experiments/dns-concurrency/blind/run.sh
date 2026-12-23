#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p results ../results
echo "Exploring the directory model"
python3 -I -B model/run_experiments.py
python3 -I -B model/check_expectations.py > results/expectations.txt || {
  cat results/expectations.txt >&2
  exit 1
}
echo "Checking directory-model proofs"
lean lean/DirRace.lean > results/lean_output.txt || {
  cat results/lean_output.txt >&2
  exit 1
}
if grep -q sorryAx results/lean_output.txt; then
  echo "Unexpected sorryAx in the checked theorems" >&2
  exit 1
fi
python3 -I -B model/replay_gap.py | tee ../results/directory-trace.txt
echo "Directory checks passed."
