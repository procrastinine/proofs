import Gacs
import Lean.Util.CollectAxioms

/-! Axiom audit. Run with `lake env lean Audit.lean` after `lake build`; this file is not part
of the `Gacs` library.

1. `#print axioms` for the proved lemmas and for the stated (unproved) `Prop`s. For a
   `def … : Prop` the audit shows that the *statement* is built without extra axioms; it says
   nothing about its truth.
2. Traverse the kernel dependencies of all declarations of all project modules (including
   non-public declarations). Fail on any axiom outside the usual three reported by Mathlib
   (in particular on `sorryAx` and on `Lean.ofReduceBool` from `native_decide`), and fail if a
   module under `Gacs/` is missing from the umbrella import. -/
open Lean Elab Command

-- proved
#print axioms Gacs.violSet_gauge
#print axioms Gacs.violSet_necStep_gauge
#print axioms Gacs.productBounded_map_gauge_iff
#print axioms Gacs.necStep_monotone
#print axioms Gacs.lowHistory_le
#print axioms Gacs.nec_lowHistory_le
#print axioms Gacs.nec_measure_false_le_lowHistory
#print axioms Gacs.GacsPerturbationV1.toV2
#print axioms Gacs.GacsPerturbation.sameTime
#print axioms Gacs.GacsPerturbation.productBounded
#print axioms Gacs.gacsPerturbationV1_dirac_detHistory
#print axioms Gacs.Converse.productBounded_not_imp_gacsPerturbation
#print axioms Gacs.GacsTheorem.toV1
#print axioms Gacs.Sparse.mono
#print axioms Gacs.exists_tile_of_window
#print axioms Gacs.tile_disjoint_of_fst
#print axioms Gacs.sparse_of_tiles
#print axioms Gacs.exists_disjoint_bad_tiles
#print axioms Gacs.exists_witness
#print axioms Gacs.sparseBound_eq
#print axioms Gacs.measure_not_sparse_le
#print axioms Gacs.measure_not_sparse_le_closed
#print axioms Gacs.measure_not_sparse_le_windows
#print axioms Gacs.ProductBounded.measure_not_sparse_le
#print axioms Gacs.StableTrajectory.gacsPerturbation
-- Toom's stability theorem for NEC majority (proved)
#print axioms Gacs.Toom.card_Cand_le
#print axioms Gacs.Toom.exists_Y
#print axioms Gacs.Toom.expl_of_cluster
#print axioms Gacs.Toom.exists_noise_set
#print axioms Gacs.Toom.nec_exists_violated_set
#print axioms Gacs.measure_false_succ_le
#print axioms Gacs.toom_nec_ennreal
#print axioms Gacs.toom_nec_productBounded_explicit
#print axioms Gacs.toom_nec_productBounded
#print axioms Gacs.toom_hypotheses_dirac
#print axioms Gacs.toom_nec_flip_productBounded_explicit
#print axioms Gacs.toom_nec_periodTwo_explicit
-- defects dominated by NEC majority with a product-bounded thermal set (proved)
#print axioms Gacs.lowHistory_le_of_good
#print axioms Gacs.nec_exists_thermal_set
#print axioms Gacs.measure_defect_succ_le
#print axioms Gacs.toom_nec_defects_dominated_ennreal
#print axioms Gacs.toom_nec_defects_dominated
#print axioms Gacs.toom_nec_ennreal_of_defects_dominated
-- Toom's theorem for NEC majority on the finite torus (proved)
#print axioms Gacs.Toom.Web.spread
#print axioms Gacs.Toom.reach_spread
#print axioms Gacs.Toom.Spread.injOn_ptProj
#print axioms Gacs.Toom.reach_shiftPt
#print axioms Gacs.Toom.reach_split
#print axioms Gacs.Toom.exists_block
#print axioms Gacs.Toom.block_size_arith
#print axioms Gacs.Toom.card_blockFamily_le
#print axioms Gacs.Toom.exists_noise_set_spread
#print axioms Gacs.Toom.nec_exists_thermal_set_spread
#print axioms Gacs.Toom.torus_defect_explained
#print axioms Gacs.measure_torus_event_le
#print axioms Gacs.measure_defect_torus_succ_le
#print axioms Gacs.toom_nec_torus_ennreal
#print axioms Gacs.toom_nec_torus_defects_dominated
#print axioms Gacs.toom_nec_torus_defects_dominated_rpow
#print axioms Gacs.toom_nec_torus_manuscript_form
-- stated only (definitions of propositions)
#print axioms Gacs.GacsTheorem
#print axioms Gacs.GacsTheoremV1
#print axioms Gacs.Gacs1986Theorem
#print axioms Gacs.PositiveRatesConjecture
#print axioms Gacs.GacsRefutesPositiveRates
#print axioms Gacs.ToomNECProductBounded

run_cmd do
  let env ← getEnv
  let mut decls : Array Name := #[]
  let mut modules : Nat := 0
  let mut theorems : Nat := 0
  for (modName, data) in env.header.moduleNames.zip env.header.moduleData do
    if modName.getRoot == `Gacs then
      modules := modules + 1
      for info in data.constants do
        decls := decls.push info.name
        if let .thmInfo _ := info then theorems := theorems + 1
  if modules < 2 || theorems == 0 then
    throwError "No project theorems were loaded."
  for file in ← System.FilePath.readDir "Gacs" do
    if file.path.extension == some "lean" then
      let some name := file.path.fileStem | throwError "Missing module name for {file.path}"
      let expected := Name.str `Gacs name
      unless env.header.moduleNames.contains expected do
        throwError "Module was omitted from the aggregate build: {expected}"
  let mut axioms : Array Name := #[]
  for decl in decls do
    for ax in ← collectAxioms decl do
      unless axioms.contains ax do axioms := axioms.push ax
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let extra := axioms.filter (fun name => !allowed.contains name)
  unless extra.isEmpty do
    throwError "Unexpected kernel axioms: {extra}"
  logInfo m!"Checked {theorems} theorem declarations in {modules} project modules. Transitive axioms: {axioms}"
