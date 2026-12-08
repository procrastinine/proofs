import EdgeSpin
import Lean.Util.CollectAxioms

/-! Axiom audit. Run with `lake env lean Audit.lean` after `lake build`; this file is not part
of the `EdgeSpin` library.

1. `#print axioms` for the headline statements.
2. Traverse the kernel dependencies of all declarations of all project modules (including
   non-public declarations). Fail on any axiom outside the usual three reported by Mathlib
   (in particular on `sorryAx` and on `Lean.ofReduceBool` from `native_decide`), and fail if a
   module under `EdgeSpin/` is missing from the umbrella import. -/
open Lean Elab Command

#print axioms EdgeSpin.selection_and_lower_bound
#print axioms EdgeSpin.existence_at_bound
#print axioms EdgeSpin.no_degeneracy_irrational_or_zero
#print axioms EdgeSpin.least_degree
#print axioms EdgeSpin.resonance_iff_odd
#print axioms EdgeSpin.K_eq_ceil
#print axioms EdgeSpin.parity_selection
#print axioms EdgeSpin.no_degeneracy_irrational_or_even
#print axioms EdgeSpin.order_bound
#print axioms EdgeSpin.witness_induced_path

run_cmd do
  let env ← getEnv
  let mut decls : Array Name := #[]
  let mut modules : Nat := 0
  let mut theorems : Nat := 0
  for (modName, data) in env.header.moduleNames.zip env.header.moduleData do
    if modName.getRoot == `EdgeSpin then
      modules := modules + 1
      for info in data.constants do
        decls := decls.push info.name
        if let .thmInfo _ := info then theorems := theorems + 1
  if modules < 2 || theorems == 0 then
    throwError "No project theorems were loaded."
  for file in ← System.FilePath.readDir "EdgeSpin" do
    if file.path.extension == some "lean" then
      let some name := file.path.fileStem | throwError "Missing module name for {file.path}"
      let expected := Name.str `EdgeSpin name
      unless env.header.moduleNames.contains expected do
        throwError "Module was omitted from the aggregate build: {expected}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut axioms : Array Name := #[]
  for decl in decls do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
      unless axioms.contains ax do axioms := axioms.push ax
  logInfo m!"Checked {theorems} theorem declarations in {modules} project modules. Transitive axioms: {axioms}"
