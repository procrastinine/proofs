import Mbl
import Lean.Util.CollectAxioms

/-!
This file is run separately after the library builds. The individual
statements give examples of the dependencies. The check below also
includes the other declarations in every project module.
-/

open Lean Elab Command

open Mbl.Heisenberg in
example : HeisenbergSubdiffusion := heisenberg_subdiffusion

#print axioms Mbl.Heisenberg.heisenberg_subdiffusion
#print axioms Mbl.Heisenberg.heisenberg_explicit
#print axioms Mbl.Heisenberg.heisenberg_power
#print axioms Mbl.Heisenberg.heisenberg_diffusion_limit
#print axioms Mbl.Heisenberg.heisenberg_wall_polynomial
#print axioms Mbl.Heisenberg.heisenberg_slow_relaxation
#print axioms Mbl.Heisenberg.heisenberg_any_power
#print axioms Mbl.Heisenberg.Experiment.independent
#print axioms Mbl.Heisenberg.Experiment.marginal
#print axioms Mbl.Heisenberg.Experiment.partition
#print axioms Mbl.Heisenberg.Experiment.mean_real
#print axioms Mbl.Heisenberg.Experiment.bond_eq_pauli
#print axioms Mbl.Heisenberg.physical_limits
#print axioms Mbl.Heisenberg.thermal_plateau
#print axioms Mbl.Heisenberg.spinMemory_eq_mean_square
#print axioms Mbl.Heisenberg.spinMemory_limit
#print axioms Mbl.Heisenberg.spinMemory_infimum
#print axioms Mbl.Heisenberg.heisenberg_spin_memory
#print axioms Mbl.Heisenberg.Transfer.uniform
#print axioms Mbl.Heisenberg.Transfer.wall_line
#print axioms Mbl.Heisenberg.heisenberg_transfer
#print axioms Mbl.Heisenberg.Rotation.insulating_intervals
#print axioms Mbl.Heisenberg.Rotation.rotation_interval_explicit
#print axioms Mbl.Heisenberg.Rotation.diagonalization
#print axioms Mbl.Heisenberg.Rotation.Windows.System.prepared
#print axioms Mbl.Heisenberg.Rotation.core_estimate
#print axioms Mbl.Heisenberg.Collar.clean_reduction
#print axioms Mbl.Heisenberg.Thermal.cutOverlap_ae
#print axioms Mbl.Heisenberg.SpreadingBound.diffusion_limit
#print axioms Mbl.Heisenberg.WallControl.polynomial
#print axioms Mbl.Heisenberg.MemoryBound.integral
#print axioms Mbl.Heisenberg.MemoryBound.not_integrable
#print axioms Mbl.Heisenberg.MemoryBound.not_isBigO

#print axioms Mbl.Memory.corr_deficit_le_hsSq
#print axioms Mbl.Memory.meanCorr_tendsto_plateau
#print axioms Mbl.Memory.plateau_best_approximation
#print axioms Mbl.Memory.Ising.Control.memory
#print axioms Mbl.Probability.Pencil.exceptional_cover
#print axioms Mbl.Probability.Ensemble.smallGap_measure
#print axioms Mbl.Probability.Walsh.limited_attraction
#print axioms Mbl.Probability.Walsh.eigenvalue_gaps_pi
#print axioms Mbl.Probability.joint_resonance_measure
#print axioms Mbl.Sun.resolvent_average
#print axioms Mbl.Sun.field_average
#print axioms Mbl.Memory.Ising.gap_failure_measure
#print axioms Mbl.Memory.Ising.Control.telescope
#print axioms Mbl.Memory.Ising.Chain.memory_dyadic
#print axioms Mbl.Memory.Ising.Chain.memory_density
#print axioms Mbl.Memory.Ising.Chain.ising_memory
#print axioms Mbl.Probability.Ensemble.captured_measure
#print axioms Mbl.Sun.Step.error_average
#print axioms Mbl.Sun.Step.change
#print axioms Mbl.Sun.Path.memory
#print axioms Mbl.Sun.Path.quantum_sun_memory
#print axioms Mbl.Memory.Ising.Island.exact_sign
#print axioms Mbl.Memory.Ising.Island.commuting_signs
#print axioms Mbl.Memory.Ising.Island.memory
#print axioms Mbl.Memory.Ising.island_failure_measure
#print axioms Mbl.Memory.boundary_motion
#print axioms Mbl.Memory.commuting_terms_bound
#print axioms Mbl.Memory.log_light_cone
#print axioms Mbl.Memory.quasilocal_log_light_cone
#print axioms Mbl.Jacobi.Green.weighted_edge
#print axioms Mbl.Probability.affine_tangent_measure
#print axioms Mbl.Memory.ProductSystem.fast_memory
#print axioms Mbl.Memory.ProductSystem.good_event
#print axioms Mbl.Memory.ProductSystem.Conditions.local_copy
#print axioms Mbl.Memory.ProductSystem.Recursion.local_diag
#print axioms Mbl.Memory.ProductSystem.Recursion.residual_diag
#print axioms Mbl.Memory.ProductSystem.OnSites.commute
#print axioms Mbl.Sun.Sequence.Chain.infinite_memory
#print axioms Mbl.Sun.Sequence.Chain.memory_sum
#print axioms Mbl.Sun.Sequence.Chain.loss_eq
#print axioms Mbl.Sun.corr_stability
#print axioms Mbl.Memory.Ising.Chain.diluted_memory_density
#print axioms Mbl.Memory.Ising.Chain.diluted_memory
#print axioms Mbl.Memory.Ising.Chain.runBound_pi
#print axioms Mbl.Memory.Ising.Chain.RunBound.isolation_failure
#print axioms Mbl.Sun.Sequence.Chain.limiting_memory
#print axioms Mbl.Sun.Sequence.Chain.uniform_limit
#print axioms Mbl.Memory.ProductSystem.zero_velocity
#print axioms Mbl.Memory.ProductSystem.ising_zero_velocity
#print axioms Mbl.Sun.Average.time_average
#print axioms Mbl.Sun.Average.lower_plateau
#print axioms Mbl.Sun.Sequence.Chain.inherit_memory
#print axioms Mbl.Sun.Sequence.Chain.tailLoss_summable
#print axioms Mbl.Sun.Sequence.Chain.energy_bound
#print axioms Mbl.Sun.Sequence.Chain.memory_lower
#print axioms Mbl.Sun.Sequence.Chain.positive_memory
#print axioms Mbl.Sun.Sequence.Chain.persistence
#print axioms Mbl.Sun.Sequence.Chain.bounded_persistence
#print axioms Mbl.Jacobi.goodPaths_measure
#print axioms Mbl.Jacobi.smallProduct_exponential
#print axioms Mbl.Jacobi.ae_simple
#print axioms Mbl.Localization.pair_resonance
#print axioms Mbl.Probability.Overlap.test
#print axioms Mbl.Probability.RealTest.sum
#print axioms Mbl.Jacobi.badJet_measure
#print axioms Mbl.Localization.anderson
#print axioms Mbl.Localization.pair_failure
#print axioms Mbl.Localization.LocalizedAt.leakage_bound
#print axioms Mbl.Sun.Sequence.Chain.adaptive_memory
#print axioms Mbl.Sun.Sequence.Chain.critical_factor
#print axioms Mbl.Jacobi.failure_scaled
#print axioms Mbl.Localization.Spin.exchange_memory
#print axioms Mbl.Localization.Spin.exchange_localization
#print axioms Mbl.Sun.jump_average
#print axioms Mbl.Sun.Sequence.Branches.memory
#print axioms Mbl.Jacobi.jacobi_spacing_scaled
#print axioms Mbl.Jacobi.jacobi_signed
#print axioms Mbl.Jacobi.jacobi_flatness
#print axioms Mbl.Jacobi.Chain.hasDerivAt_gradient
#print axioms Mbl.Localization.Spin.exists_diagonalizer
#print axioms Mbl.Jacobi.spin_physical_spacing
#print axioms Mbl.Jacobi.spin_ae
#print axioms Mbl.Jacobi.Sectors.physical_measure
#print axioms Mbl.Probability.SpectralBlock.crossing_measure
#print axioms Mbl.Localization.Spin.exchange_polarization
#print axioms Mbl.Localization.Sector.physical_localization
#print axioms Mbl.Grain.vacuum_prefix
#print axioms Mbl.Grain.pure_point_filter
#print axioms Mbl.Grain.Arm.decay
#print axioms Mbl.Grain.contact
#print axioms Mbl.Jacobi.Mobile.physical_spacing_uniform
#print axioms Mbl.Jacobi.Mobile.physical_ae
#print axioms Mbl.Jacobi.Mobile.path_hamiltonian
#print axioms Mbl.Jacobi.Mobile.conditioned_spacing
#print axioms Mbl.Jacobi.Mobile.random_spacing
#print axioms Mbl.Jacobi.Mobile.random_ae
#print axioms Mbl.Localization.Bridge.random_barrier
#print axioms Mbl.Localization.Bridge.HasSplit.physical
#print axioms Mbl.Probability.affine_jet_cover
#print axioms Mbl.Probability.SpectralBlock.weighted_order_measure
#print axioms Mbl.Probability.affine_quasi_cross_cover
#print axioms Mbl.Probability.ConditionalBound.quasi_measure
#print axioms Mbl.Localization.Extension.all_intervals_exponent
#print axioms Mbl.Localization.Extension.Good.enlargement
#print axioms Mbl.Localization.Extension.all_volume_spin
#print axioms Mbl.Localization.Extension.volume_consistency
#print axioms Mbl.Localization.Extension.Consistent.spin_compare
#print axioms Mbl.Localization.Bridge.sharp_barrier_inter
#print axioms Mbl.Grain.pair_filter
#print axioms Mbl.Barrier.separated
#print axioms Mbl.Barrier.round_sign
#print axioms Mbl.Barrier.affine_rounding
#print axioms Mbl.Barrier.conditional_rounding
#print axioms Mbl.Barrier.renew
#print axioms Mbl.TraceBasis.Measurement.round
#print axioms Mbl.TraceBasis.Projective.matchBasis
#print axioms Mbl.TraceBasis.integrated_update
#print axioms Mbl.TraceBasis.Tower.criterion
#print axioms Mbl.TraceBasis.Tower.simultaneous
#print axioms Mbl.TraceBasis.Tower.lower
#print axioms Mbl.TraceBasis.Tower.tests_criterion
#print axioms Mbl.Sun.Sequence.Branches.simultaneous_moments
#print axioms Mbl.Localization.Extension.all_volume_eigenstates
#print axioms Mbl.Localization.Extension.eigenstate_clustering
#print axioms Mbl.Localization.Spin.interacting_separation
#print axioms Mbl.Localization.Spin.interacting_marked
#print axioms Mbl.Probability.Occupied.signed_orders_measure
#print axioms Mbl.Jacobi.signed_frequency_measure
#print axioms Mbl.Limits.Dynamics.mean_ergodic
#print axioms Mbl.Limits.Signs.matched_sign
#print axioms Mbl.Limits.Dynamics.Converges.memory_limits
#print axioms Mbl.Limits.Edge.edge_memory
#print axioms Mbl.Localization.Generic.randomField_separated
#print axioms Mbl.Nonresonance.Branches.traceRelations_of_local
#print axioms Mbl.LateTime.independent_bounded
#print axioms Mbl.LateTime.commutator_trace
#print axioms Mbl.LateTime.ising_bonds_zz
#print axioms Mbl.LateTime.PhaseGradient.phase_concentration
#print axioms Mbl.LateTime.single_space_spreading
#print axioms Mbl.Localization.Entanglement.Moment.Orthogonal.largest_phase
#print axioms Mbl.Localization.Entanglement.choi_all_sites
#print axioms Mbl.Limits.Signs.conserved_sign
#print axioms Mbl.Limits.Dynamics.HasLaw.frequency_band
#print axioms Mbl.Limits.Edge.geometric_memory
#print axioms Mbl.Nonresonance.holomorphic_identity
#print axioms Mbl.Nonresonance.TraceRelations.nonresonant
#print axioms Mbl.LateTime.otoc_local
#print axioms Mbl.LateTime.commutator_two
#print axioms Mbl.LateTime.ising_yy
#print axioms Mbl.LateTime.ising_density_average
#print axioms Mbl.LateTime.sector_spreading
#print axioms Mbl.LateTime.exchange_spreading
#print axioms Mbl.LateTime.dephasing_upper
#print axioms Mbl.LateTime.vector_dephasing
#print axioms Mbl.LateTime.transition_average
#print axioms Mbl.Localization.Entanglement.finite_purity
#print axioms Mbl.Localization.Entanglement.Exterior.fourth_mean
#print axioms Mbl.Localization.Entanglement.Exterior.front_fraction
#print axioms Mbl.Localization.Entanglement.infinite_fraction
#print axioms Mbl.Front.Scales.quench
#print axioms Mbl.LateTime.frame_fronttime
#print axioms Mbl.Localization.Heavy.Block.dynamics
#print axioms Mbl.Front.trials
#print axioms Mbl.Localization.Entanglement.limit_fraction
#print axioms Mbl.Localization.Heavy.match_unitary
#print axioms Mbl.Localization.Heavy.divided_norm
#print axioms Mbl.Probability.Front.frontrecords
#print axioms Mbl.Probability.Front.frontsequence
#print axioms Mbl.Probability.Front.TrialLaw.nested
#print axioms Mbl.Localization.Heavy.Block.diagonalize
#print axioms Mbl.Localization.Heavy.Hierarchy.two_sided
#print axioms Mbl.Localization.Heavy.Hierarchy.truncation
#print axioms Mbl.Counting.joint_normalized
#print axioms Mbl.Counting.moment_le
#print axioms Mbl.Transport.exp_tilted_propagator
#print axioms Mbl.Counting.Cut.tail_bound
#print axioms Mbl.Limits.CutScale.grid
#print axioms Mbl.Limits.CutScale.select
#print axioms Mbl.Counting.uniform
#print axioms Mbl.Counting.transfer
#print axioms Mbl.Retention.sum_moments
#print axioms Mbl.Retention.bound_of_block_laws
#print axioms Mbl.Retention.bound_of_site_laws
#print axioms Mbl.Counting.Retention.linear_memory
#print axioms Mbl.Retention.spin_memory
#print axioms Mbl.Counting.Retention.record
#print axioms Mbl.Counting.Retention.escape
#print axioms Mbl.Counting.Block.Measurements.retention
#print axioms Mbl.Counting.Block.retention
#print axioms Mbl.Counting.Block.escape
#print axioms Mbl.Counting.tracial_marginals
#print axioms Mbl.Counting.correction_minimum
#print axioms Mbl.Counting.correction
#print axioms Mbl.Counting.correction_tail
#print axioms Mbl.Counting.Retention.fixed_range
#print axioms Mbl.Counting.Retention.one_cut
#print axioms Mbl.Transport.current_integral
#print axioms Mbl.Transport.msd
#print axioms Mbl.Transport.current_correlation
#print axioms Mbl.Transport.SmallFlow.current
#print axioms Mbl.Transport.SmallFlow.wave
#print axioms Mbl.Transport.SmallFlow.laplace
#print axioms Mbl.Transport.SmallFlow.transport
#print axioms Mbl.Transport.bulk
#print axioms Mbl.Transport.volume_first
#print axioms Mbl.Limits.Dynamics.SlowTime.not_integrable
#print axioms Mbl.Limits.Dynamics.SlowWindows.off_energy
#print axioms Mbl.Limits.Slow.local_spectrum
#print axioms Mbl.Intervals.Pivots.Dominance.inverse
#print axioms Mbl.Intervals.Pivots.Covered.joint
#print axioms Mbl.Intervals.Lists.Joint.tail
#print axioms Mbl.Intervals.Pivots.Tests.localprob
#print axioms Mbl.Intervals.Pivots.System.success
#print axioms Mbl.Intervals.Pivots.search
#print axioms Mbl.Sun.Avalanche.Process.Controls.shell_increment
#print axioms Mbl.Sun.Avalanche.Process.Controls.word
#print axioms Mbl.Sun.Avalanche.Process.Controls.volume
#print axioms Mbl.Sun.Avalanche.Process.Controls.atom
#print axioms Mbl.Sun.Avalanche.Process.Controls.radius
#print axioms Mbl.Counting.Block.TracialLaw.memory
#print axioms Mbl.Counting.Block.tracial_retention
#print axioms Mbl.Counting.CostLaw.lower
#print axioms Mbl.Counting.spin_of_correction
#print axioms Mbl.Counting.Block.triangular_mean
#print axioms Mbl.Counting.Block.triangular_corr
#print axioms Mbl.Counting.Block.window_eq
#print axioms Mbl.Counting.Twist.near_pair
#print axioms Mbl.Counting.Twist.Translates.uniform
#print axioms Mbl.Counting.Twist.Rotation.permanent
#print axioms Mbl.Counting.Twist.Rotation.quenched
#print axioms Mbl.Counting.Twist.Rotation.of_correction
#print axioms Mbl.Counting.Escape.mixture_dichotomy
#print axioms Mbl.Counting.Escape.slides_of_no_angles
#print axioms Mbl.Counting.Retention.cost_diverges
#print axioms Mbl.Counting.LocalRecord.packing
#print axioms Mbl.Counting.LocalRecord.ae_missing
#print axioms Mbl.Counting.LocalRecord.lift
#print axioms Mbl.Counting.LocalRecord.positive
#print axioms Mbl.Counting.eigenstate_fraction
#print axioms Mbl.Counting.purity_return
#print axioms Mbl.Counting.quasimode_forward
#print axioms Mbl.Counting.quasimode_reverse
#print axioms Mbl.Counting.quasimode_reverse_zero
#print axioms Mbl.Counting.quasimode_schmidt
#print axioms Mbl.Counting.QuasimodeBox.Weak.tight
#print axioms Mbl.Counting.QuasimodeBox.Weak.escape
#print axioms Mbl.Counting.QuasimodeBox.Weak.tight_iff_single
#print axioms Mbl.Counting.EnergySchmidt.quasimode
#print axioms Mbl.Counting.EnergySchmidt.charFun_twisted
#print axioms Mbl.Counting.EnergySchmidt.mean_bound
#print axioms Mbl.Counting.EnergySchmidt.tight_of_frequent
#print axioms Mbl.Counting.EnergySchmidt.SchmidtDecay.mean_tendsto
#print axioms Mbl.Counting.SchmidtFilter.contractive
#print axioms Mbl.Counting.SchmidtFilter.witness
#print axioms Mbl.Counting.Round.harmonic
#print axioms Mbl.Counting.Round.Sample.rounding
#print axioms Mbl.Counting.Ballistic.Swaps.telescoping
#print axioms Mbl.Counting.Ballistic.Swaps.cut
#print axioms Mbl.Counting.Ballistic.line_motion
#print axioms Mbl.Counting.PowerDrop.step
#print axioms Mbl.Counting.PowerDrop.pair
#print axioms Mbl.Counting.Power.slope_rest
#print axioms Mbl.Counting.Power.short_angle
#print axioms Mbl.Counting.Power.remote_taylor
#print axioms Mbl.Counting.Power.spatial_approx
#print axioms Mbl.Counting.Power.overlap_of_ends
#print axioms Mbl.Counting.Power.square_approx
#print axioms Mbl.Counting.Power.total_growth
#print axioms Mbl.Counting.Power.short_bounds
#print axioms Mbl.Counting.Power.assemble
#print axioms Mbl.Counting.PowerCosts.uniform
#print axioms Mbl.Counting.PowerDecay.all_times
#print axioms Mbl.Counting.PowerDecay.patch_schmidt
#print axioms Mbl.Counting.RarePattern.iid
#print axioms Mbl.Counting.RarePattern.vanishing
#print axioms Mbl.Counting.MultipleCuts.product_moment
#print axioms Mbl.Counting.MultipleCuts.Selected.families
#print axioms Mbl.Counting.MultipleCuts.best_overlap

run_cmd do
  let env ← getEnv
  let mut decls : Array Name := #[]
  let mut modules : Nat := 0
  let mut theorems : Nat := 0
  for (modName, data) in env.header.moduleNames.zip env.header.moduleData do
    if modName.getRoot == `Mbl then
      modules := modules + 1
      for info in data.constants do
        decls := decls.push info.name
        if let .thmInfo _ := info then theorems := theorems + 1
  if modules < 2 || theorems == 0 then
    throwError "No project theorems were loaded."
  for path in ← System.FilePath.walkDir "Mbl" do
    if path.extension == some "lean" then
      let expected := (path.withExtension "").components.foldl Name.str .anonymous
      unless env.header.moduleNames.contains expected do
        throwError "Missing import for {expected} in Mbl.lean"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut axioms : Array Name := #[]
  for decl in decls do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
      unless axioms.contains ax do axioms := axioms.push ax
  logInfo m!"Checked {theorems} theorem declarations in {modules} project modules. Transitive axioms: {axioms}"
