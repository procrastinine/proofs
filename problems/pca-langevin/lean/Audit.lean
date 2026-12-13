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
#print axioms Gacs.GacsPerturbation.fullPast
#print axioms Gacs.GacsPerturbation.toV1
#print axioms Gacs.gacsPerturbation_iff_v1
#print axioms Gacs.GacsTheoremV1.toV2
#print axioms Gacs.GacsPerturbation.sameTime
#print axioms Gacs.GacsPerturbation.productBounded
#print axioms Gacs.gacsPerturbationV1_dirac_detHistory
#print axioms Gacs.Converse.productBounded_not_imp_gacsPerturbation
#print axioms Gacs.GacsTheorem.toV1
#print axioms Gacs.Registers.follow_violations
#print axioms Gacs.Registers.follow_productBounded
#print axioms Gacs.Registers.follow_stable
#print axioms Gacs.Registers.shift_even
#print axioms Gacs.Registers.cyclic_word
#print axioms Gacs.Registers.clocks_of_gacs1986
#print axioms Gacs.Gacs1986Theorem.remembers
#print axioms Gacs.Hybrid.Expansion.weighted
#print axioms Gacs.Hybrid.Circuit.amplitude
#print axioms Gacs.Hybrid.born_apply
#print axioms Gacs.Hybrid.Circuit.path
#print axioms Gacs.Hybrid.Circuit.born_weighted
#print axioms Gacs.Hybrid.Wiring.correct
#print axioms Gacs.Hybrid.Experiment.weighted
#print axioms Gacs.Hybrid.Experiment.local_budget
#print axioms Gacs.Hybrid.Experiment.productBounded
#print axioms Gacs.Hybrid.Experiment.majority
#print axioms Gacs.Hybrid.Experiment.majority_until
#print axioms Gacs.Hybrid.clock_output
#print axioms Gacs.Hybrid.RecordBound.expand
#print axioms Gacs.Hybrid.RecordBound.bin_cost
#print axioms Gacs.Hybrid.RecordBound.coarsen
#print axioms Gacs.Hybrid.RecordBound.multiscale
#print axioms Gacs.Hybrid.RecordBound.tail
#print axioms Gacs.Hybrid.Experiment.multiscale_output
#print axioms Gacs.Toom.walkCover_covers
#print axioms Gacs.Toom.walkCover_size
#print axioms Gacs.Toom.walkCover_card
#print axioms Gacs.Hybrid.Power.dense_le
#print axioms Gacs.Hybrid.Power.output_bound
#print axioms Gacs.Hybrid.Power.record_estimate
#print axioms Gacs.Hybrid.Power.coherent_threshold
#print axioms Gacs.Hybrid.Power.site_threshold
#print axioms Gacs.Bursts.Source.independent_product
#print axioms Gacs.Bursts.stable
#print axioms Gacs.Bursts.Cross.triangle
#print axioms Gacs.Bursts.Cross.tail
#print axioms Gacs.Bursts.Cross.unstable
#print axioms Gacs.Bursts.stable_iff
#print axioms Gacs.Hybrid.diagonal_bound
#print axioms Gacs.Hybrid.Circuit.compare
#print axioms Gacs.Smooth.Form.combine_pays
#print axioms Gacs.Smooth.Cover.tree
#print axioms Gacs.Smooth.one_gate
#print axioms Gacs.Smooth.Scores.witness
#print axioms Gacs.Hybrid.Wiring.flags_next
#print axioms Gacs.Hybrid.Wiring.flags_final
#print axioms Gacs.Hybrid.Experiment.score_bound
#print axioms Gacs.Hybrid.Coherent.total
#print axioms Gacs.Hybrid.Coherent.dense
#print axioms Gacs.Hybrid.Coherent.local_threshold
#print axioms Gacs.Hybrid.Coherent.site_threshold
#print axioms Gacs.Hybrid.Pulses.failure
#print axioms Gacs.Hybrid.PulsePlan.tail
#print axioms Gacs.Hybrid.Coherent.Crosses.failure
#print axioms Gacs.Hybrid.Coherent.unstable
#print axioms Gacs.Hybrid.Coherent.stable_iff
#print axioms Gacs.Readout.residual_bound
#print axioms Gacs.Readout.flips_le
#print axioms Gacs.Readout.Model.column_bound
#print axioms Gacs.Readout.Model.passage
#print axioms Gacs.Readout.Model.log_passage
#print axioms Gacs.Readout.Model.slow_state
#print axioms Gacs.Readout.Model.switching
#print axioms Gacs.Readout.Spins.loss_ge
#print axioms Gacs.Readout.Spins.lift_generator
#print axioms Gacs.Readout.Spins.switching
#print axioms Gacs.Readout.Square.reads
#print axioms Gacs.Readout.Square.recover
#print axioms Gacs.Readout.Square.switching
#print axioms Gacs.Readout.Square.scaled
#print axioms Gacs.Readout.Square.switched
#print axioms Gacs.Readout.Square.switching_limit
#print axioms Gacs.Readout.Square.power_limit
#print axioms Gacs.Readout.positive_evolution
#print axioms Gacs.Readout.positive_master
#print axioms Gacs.Readout.master_nonneg
#print axioms Gacs.Readout.Spins.master_eq
#print axioms Gacs.Readout.Spins.law
#print axioms Gacs.Readout.pullback_bound
#print axioms Gacs.Readout.depth_bound
#print axioms Gacs.Readout.Spins.future
#print axioms Gacs.Readout.compare
#print axioms Gacs.Readout.Model.classical_law
#print axioms Gacs.Readout.Model.error_atom
#print axioms Gacs.Readout.Model.price_error
#print axioms Gacs.Readout.Model.Activity.growth
#print axioms Gacs.Readout.Spins.poisson
#print axioms Gacs.Readout.Square.arms_bound
#print axioms Gacs.Readout.Square.all_loss
#print axioms Gacs.Readout.Square.perimeter_write
#print axioms Gacs.Readout.Square.activity
#print axioms Gacs.Readout.Square.poisson
#print axioms Gacs.Readout.Square.scaled_poisson
#print axioms Gacs.Readout.Square.poisson_limit
#print axioms Gacs.Readout.Square.fails_iff
#print axioms Gacs.Readout.Square.early
#print axioms Gacs.Readout.Square.early_simple
#print axioms Gacs.Readout.Square.early_limit
#print axioms Gacs.LocalWeights.Control.deletion
#print axioms Gacs.LocalWeights.Footprints.compare
#print axioms Gacs.LocalWeights.Response.admissible
#print axioms Gacs.LocalWeights.ArrayCircuit.expansion
#print axioms Gacs.LocalWeights.ArrayCircuit.Read.positive
#print axioms Gacs.LocalWeights.ArrayCircuit.Read.change_one
#print axioms Gacs.LocalWeights.ArrayCircuit.Read.compare
#print axioms Gacs.LocalWeights.Frame.joint
#print axioms Gacs.LocalWeights.Frame.Branches.stochastic
#print axioms Gacs.LocalWeights.Frame.Branches.separable
#print axioms Gacs.LocalWeights.Control.cone_deletion
#print axioms Gacs.LocalWeights.Interaction.sum_mem
#print axioms Gacs.Depolarization.remove_set
#print axioms Gacs.Depolarization.Turn.crossing
#print axioms Gacs.Depolarization.derivative
#print axioms Gacs.Depolarization.Peak.rate_scaled
#print axioms Gacs.Depolarization.smoothing
#print axioms Gacs.Depolarization.after_log
#print axioms Gacs.Feedback.Coupling.norm_le
#print axioms Gacs.Feedback.Coupling.local_read
#print axioms Gacs.Feedback.turn_cost
#print axioms Gacs.Feedback.skew
#print axioms Gacs.Feedback.solves
#print axioms Gacs.Feedback.continuation
#print axioms Gacs.Feedback.branch
#print axioms Gacs.Feedback.total_probability
#print axioms Gacs.Feedback.tested
#print axioms Gacs.Feedback.Mask.repeated
#print axioms Gacs.Feedback.Mask.small_source
#print axioms Gacs.Feedback.Paths.crossing
#print axioms Gacs.Feedback.Paths.wedge
#print axioms Gacs.Feedback.Paths.Barrier.forced
#print axioms Gacs.Detection.recorded
#print axioms Gacs.Detection.drift
#print axioms Gacs.Detection.Run.waiting
#print axioms Gacs.Detection.first_reads
#print axioms Gacs.Detection.expansion
#print axioms Gacs.Growth.clean_blocks
#print axioms Gacs.Growth.persistent
#print axioms Gacs.Growth.Pulse.protect
#print axioms Gacs.Growth.PulseStep.fills
#print axioms Gacs.Detection.Generator.weighted_norm
#print axioms Gacs.Detection.Cut.joint
#print axioms Gacs.Detection.moments
#print axioms Gacs.Detection.Generator.interaction
#print axioms Gacs.Detection.clearing
#print axioms Gacs.Feedback.Coupling.gram
#print axioms Gacs.Feedback.Snapshot.overlap
#print axioms Gacs.Feedback.Snapshot.common
#print axioms Gacs.Feedback.Snapshot.fixed
#print axioms Gacs.Erasure.log_sum
#print axioms Gacs.Erasure.exchangeable
#print axioms Gacs.Erasure.independent
#print axioms Gacs.Erasure.contract
#print axioms Gacs.Erasure.Tensorizes.factors
#print axioms Gacs.Erasure.kernel_bound
#print axioms Gacs.Erasure.Incidence.retained
#print axioms Gacs.Erasure.Incidence.reconstruct
#print axioms Gacs.Erasure.Incidence.contract
#print axioms Gacs.Erasure.Incidence.Positive.decay
#print axioms Gacs.Erasure.chain
#print axioms Gacs.Erasure.product_tensorizes
#print axioms Gacs.Erasure.variation_sq
#print axioms Gacs.Erasure.Incidence.Positive.tv
#print axioms Gacs.Erasure.Incidence.Positive.product_tv
#print axioms Gacs.Erasure.information_after
#print axioms Gacs.Erasure.spatial_bound
#print axioms Gacs.Erasure.spent
#print axioms Gacs.Erasure.budget
#print axioms Gacs.Erasure.Incidence.erased_mass
#print axioms Gacs.Erasure.Incidence.Positive.storage
#print axioms Gacs.Erasure.Bits.readable
#print axioms Gacs.Erasure.Incidence.Positive.rare
#print axioms Gacs.Erasure.Incidence.Positive.lifetime
#print axioms Gacs.Correlation.hs_le_rank
#print axioms Gacs.Correlation.link_rank
#print axioms Gacs.Correlation.overlap_log
#print axioms Gacs.Correlation.gram_bound
#print axioms Gacs.Correlation.diagonal_le_rank
#print axioms Gacs.Correlation.FullSpectra.information
#print axioms Gacs.Correlation.rank_change
#print axioms Gacs.Correlation.purify
#print axioms Gacs.Correlation.mutual_le_log_rank
#print axioms Gacs.Correlation.mutual_le_bond
#print axioms Gacs.Fault.Tests.weighted_map
#print axioms Gacs.Fault.value_product
#print axioms Gacs.Fault.conditional_product
#print axioms Gacs.Fault.conditional_bound
#print axioms Gacs.Predictable.Plan.normalized
#print axioms Gacs.Predictable.Plan.anytime
#print axioms Gacs.GacsPerturbation.adaptive
#print axioms Gacs.Predictable.Example.random_price
#print axioms Gacs.Predictable.Example.selection
#print axioms Gacs.Fault.Allocation.bound
#print axioms Gacs.Retry.exponential
#print axioms Gacs.Retry.Protocol.bound
#print axioms Gacs.LocalWeights.Control.inCone_of_separated
#print axioms Gacs.LocalWeights.Control.Operator.controlled
#print axioms Gacs.LocalWeights.Control.Operator.lower
#print axioms Gacs.LocalWeights.Footprints.compare_region
#print axioms Gacs.LocalWeights.Tilt.posterior
#print axioms Gacs.LocalWeights.Tilt.conditioned
#print axioms Gacs.LocalWeights.SpinFactors.operator
#print axioms Gacs.LocalWeights.ArrayCircuit.OperatorRead.lower
#print axioms Gacs.Hybrid.Input.part_le
#print axioms Gacs.Hybrid.Circuit.from_record
#print axioms Gacs.LocalWeights.Tilt.input_bound
#print axioms Gacs.Bath.Profiles.posterior
#print axioms Gacs.Bath.lp_unbounded
#print axioms Gacs.Critical.first_valid
#print axioms Gacs.Critical.second_valid
#print axioms Gacs.Critical.reference
#print axioms Gacs.Critical.reconstruct
#print axioms Gacs.Critical.one_cost
#print axioms Gacs.Critical.two_cost
#print axioms Gacs.Critical.Drive.singleton
#print axioms Gacs.Critical.Drive.Small.cost_one
#print axioms Gacs.Critical.Drive.Small.entries
#print axioms Gacs.Critical.Drive.Small.separable
#print axioms Gacs.Erasure.Bits.readable_on
#print axioms Gacs.Erasure.Incidence.Local.loss
#print axioms Gacs.Erasure.debit
#print axioms Gacs.Erasure.Incidence.Decodes.info
#print axioms Gacs.Erasure.Incidence.all_regions
#print axioms Gacs.Erasure.Probe.Margin.positive
#print axioms Gacs.Erasure.Probe.Margin.total_effect
#print axioms Gacs.Erasure.Probe.Margin.read
#print axioms Gacs.Erasure.Probe.Margin.all_regions
#print axioms Gacs.Critical.Witness.sign
#print axioms Gacs.Critical.Witness.determinant
#print axioms Gacs.Critical.Witness.pair_integral
#print axioms Gacs.Critical.Witness.pair_sign
#print axioms Gacs.Critical.Witness.shared_edge
#print axioms Gacs.Critical.Witness.repeated_edge
#print axioms Gacs.PCA.initial
#print axioms Gacs.PCA.transition
#print axioms Gacs.PCA.trajectory
#print axioms Gacs.PCA.perturbation
#print axioms Gacs.Ergodic.field
#print axioms Gacs.RemembersV1.noisy_not_ergodic
#print axioms Gacs.GacsTheoremV1.refutes
#print axioms Gacs.gacs_refutes_positive_rates
#print axioms Gacs.Gacs1986Theorem.refutes
#print axioms Gacs.measure_bad_scale_le
#print axioms Gacs.SparseDescent.error_le
#print axioms Gacs.SparseDescent.stable
#print axioms Gacs.StableTrajectory.advance
#print axioms Gacs.HierarchicalRule.gacs
#print axioms Gacs.HierarchicalRule.refutes
#print axioms Gacs.PCA.marginal
#print axioms Gacs.PCA.continuous_evolve
#print axioms Gacs.PCA.periodic_limit
#print axioms Gacs.PCA.invariant_exists
#print axioms Gacs.RemembersV1.two_invariant
#print axioms Gacs.Gacs1986Theorem.two_invariant
#print axioms Gacs.Gacs1986Theorem.periodic_laws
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
#print axioms Gacs.measure_not_sparse_lt_exponent
#print axioms Gacs.exists_minimal_obstruction
#print axioms Gacs.card_ge_of_not_sparse
#print axioms Gacs.exists_product_sparsity_lower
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
#print axioms Gacs.Toom.Web.rooted
#print axioms Gacs.Toom.card_treeCand_le
#print axioms Gacs.Toom.exists_treeCand
#print axioms Gacs.toom_nec_quadratic
#print axioms Gacs.toom_nec_quadratic_explicit
#print axioms Gacs.toom_nec_series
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
#print axioms Gacs.toom_nec_torus_gacs_form
-- Collective readout on the torus
#print axioms Gacs.Toom.pack_disjoint
#print axioms Gacs.Toom.measure_packEvent_le
#print axioms Gacs.Toom.count_intersections
#print axioms Gacs.measure_torusBlockEvent_le
#print axioms Gacs.failure_has_row
#print axioms Gacs.probeFailure_packs
#print axioms Gacs.toom_nec_torus_probe_majority
#print axioms Gacs.toom_nec_torus_majority
#print axioms Gacs.toom_nec_torus_majority_until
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
