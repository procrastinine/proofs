#!/usr/bin/env sh
set -eu
cd "$(dirname "$0")"
export LEAN_ABORT_ON_PANIC=1
lean --version

if [ "$#" -eq 0 ]; then
  lake build
  lake env lean Audit.lean
elif [ "$#" -eq 1 ] && [ "$1" = heisenberg ]; then
  lake build Mbl.Heisenberg.Theorem
  lake env lean --stdin <<'LEAN'
import Mbl.Heisenberg.Theorem
import Lean.Util.CollectAxioms

open Mbl.Heisenberg Lean

example : HeisenbergSubdiffusion := heisenberg_subdiffusion
example {W : ℝ} (hW : 1 < W) (hL : 1000 ≤ Real.log (Real.log W)) :
    Experiment.Conclusions W (exponent (1/262144) W) :=
  (heisenberg_explicit hW hL).experiments

#check heisenberg_subdiffusion
#print axioms heisenberg_subdiffusion

run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for ax in ← collectAxioms ``heisenberg_subdiffusion do
    unless allowed.contains ax do
      throwError "Unexpected axiom {ax}"
LEAN

  proof=$(mktemp "${TMPDIR:-/tmp}/heisenberg.XXXXXXXX")
  trap 'rm -f "$proof"' EXIT
  echo 'Exporting Theorem 1.1 with its dependencies'
  lake env leanexport Mbl.Heisenberg.Theorem -- Mbl.Heisenberg.heisenberg_subdiffusion > "$proof"
  test -s "$proof"
  lake env leanchecker --silent --from-export "$proof"
  echo 'The Lean kernel accepted the exported proof of Theorem 1.1.'
else
  echo 'Usage: ./verify.sh [heisenberg]' >&2
  exit 2
fi
