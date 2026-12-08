import Kpz
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

#print axioms Kpz.Headline.swap_chain_three_halves
#print axioms Kpz.Singlet.singletBondDiffusive
#print axioms Kpz.Singlet.singlet_bond_closing
#print axioms Kpz.Singlet.singlet_response
#print axioms Kpz.Noise.noiseDiffusion
#print axioms Kpz.Noise.noiseDiffusionLimit
#print axioms Kpz.Experiment.transfer_moments
#print axioms Kpz.Experiment.transfer_moments_finite
#print axioms Kpz.Experiment.wall_strength
#print axioms Kpz.Experiment.twomeas_rate
#print axioms Kpz.Experiment.small_transfer
#print axioms Kpz.Experiment.brickwork_fsim_law
#print axioms Kpz.Mixture.mixture_two
#print axioms Kpz.Mixture.mixture_identity
#print axioms Kpz.Mixture.mixture_identity_three
#print axioms Kpz.Mixture.mixture_law
#print axioms Kpz.Mixture.mixture_law_three
#print axioms Kpz.Rep.class_expansion
#print axioms Kpz.Rep.starProjection_fixSub_mem_closure_convexHull
#print axioms Kpz.Rep.starProjection_fixSub_le
#print axioms Kpz.Rep.map_starProjection_fixSub
#print axioms Kpz.Noise.noiseClass
#print axioms Kpz.Noise.noisePD
#print axioms Kpz.Noise.noiseCauchyLimit
#print axioms Kpz.Noise.classicalWalk
#print axioms Kpz.Noise.classicalWalkLift
#print axioms Kpz.Noise.window_of_three_le
#print axioms Kpz.Noise.noiseDiffusion_of_three_le
#print axioms Kpz.Noise.noiseDiffusionLimit_of_three_le
#print axioms Kpz.Noise.noiseCauchyLimit_of_three_le
#print axioms Kpz.Noise.noiseGaussianLimit
#print axioms Kpz.Noise.norm_infCorr_le
#print axioms Kpz.Noise.summable_norm_infCorr
#print axioms Kpz.Noise.tendsto_infF
#print axioms Kpz.LaxFamily.lfOnesite
#print axioms Kpz.LaxFamily.lfOnesiteIII
#print axioms Kpz.LaxFamily.lfCurrent
#print axioms Kpz.LaxFamily.permLaxFamily
#print axioms Kpz.LaxFamily.lfFloorLower
#print axioms Kpz.LaxFamily.lfFreshR7
#print axioms Kpz.LaxFamily.lfFresh_attained
#print axioms Kpz.LaxFamily.lfFresh_spectators
#print axioms Kpz.LaxFamily.lfFresh_spectators_attained
#print axioms Kpz.LaxFamily.lfFloorLowerK
#print axioms Kpz.LaxFamily.wedgeLaxFamily
#print axioms Kpz.LaxFamily.permLaxFamilyExists
#print axioms Kpz.LaxFamily.wedgeLaxFamilyExists
#print axioms Kpz.Setting.Bond.chainData
#print axioms Kpz.LaxFamily.chainData_of_setting
#print axioms Kpz.Setting.Bond.fibreData
#print axioms Kpz.Setting.Bond.ward_fib
#print axioms Kpz.Singlet.tendsto_transferVariance
#print axioms Kpz.Singlet.Vt_bounds
#print axioms Kpz.LaxFamily.laxFibreCore
#print axioms Kpz.Rows.lax_overlap
#print axioms Kpz.Rows.lax_window
#print axioms Kpz.Rows.lax_Trow_comm
#print axioms Kpz.LaxFamily.sector_law
#print axioms Kpz.LaxFamily.sector_law_site
#print axioms Kpz.LaxFamily.absorbs_of_supersolution
#print axioms Kpz.LaxFamily.lax_absorbs
#print axioms Kpz.LaxFamily.lax_rows
#print axioms Kpz.LaxFamily.laxRow_comm
#print axioms Kpz.LaxFamily.laxFam_skew
#print axioms Kpz.LaxFamily.lax_gate_kap
#print axioms Kpz.LaxFamily.lax_gate_torus
#print axioms Kpz.LaxFamily.lax_xv_mem
#print axioms Kpz.LaxFamily.lax_oneSite
#print axioms Kpz.LaxFamily.lax_reality
#print axioms Kpz.LaxFamily.lax_localize
#print axioms Kpz.Rows.rowStable_SymSet
#print axioms Kpz.Rows.symSet_noOneSite
#print axioms Kpz.Rows.Gate.Kap_Trow_of
#print axioms Kpz.Rows.Gate.Gam_Trow_of
#print axioms Kpz.Rows.Gate.Adj_Trow
#print axioms Kpz.LaxChain.current
#print axioms Kpz.LaxChain.floor_exact
#print axioms Kpz.LaxChain.floor
#print axioms Kpz.LaxChain.bond
#print axioms Kpz.LaxChain.spatial_bounds
#print axioms Kpz.LaxChain.second_moment
#print axioms Kpz.LaxChain.kappa_le_two_W
#print axioms Kpz.LaxChain.perm_constants
#print axioms Kpz.Inputs.endSym
#print axioms Kpz.Inputs.pieri
#print axioms Kpz.Inputs.bochner
#print axioms Kpz.Inputs.levy
#print axioms Kpz.Inputs.spectral

/-! Axiom audit. Run with `lake env lean Audit.lean` after `lake build`; this file is not part
of the `Kpz` library.

1. `#print axioms` for the main theorems.
2. Traverse the kernel dependencies of all declarations of all project modules (including
   non-public declarations). Fail on any axiom outside the usual three reported by Mathlib
   (in particular on `sorryAx` and on `Lean.ofReduceBool` from `native_decide`), and fail if a
   module under `Kpz/` is missing from the umbrella import `Kpz.lean`.

The abstract estimates quantify over `Kpz.Fibre`, `Kpz.Chain` and `Kpz.ZeroMomentum.ChainZero`.
The concrete construction proves their fields. The audit checks the public theorem types
and the transitive axioms of the entire project. -/
open Lean Elab Command

-- `Kpz.Lax` (Kpz/Lax): lem:lax-algebra (i), (iii)-(vi); lem:onesite (i)-(iii), (v)
#print axioms Kpz.Lax.X_mul_X
#print axioms Kpz.Lax.Z_mul_Z
#print axioms Kpz.Lax.star_R_mul_R
#print axioms Kpz.Lax.R_mul_star_R
#print axioms Kpz.Lax.star_R0
#print axioms Kpz.Lax.X_comm_Q_add_site
#print axioms Kpz.Lax.lax_iv
#print axioms Kpz.Lax.sutherland
#print axioms Kpz.Lax.telescoping
#print axioms Kpz.Lax.R0_conj
#print axioms Kpz.Lax.onesite_i
#print axioms Kpz.Lax.onesite_ii
#print axioms Kpz.Lax.onesite_iii
#print axioms Kpz.Lax.onesite_iii'
#print axioms Kpz.Lax.onesite_v
-- `Kpz.Lax`: concrete Sym^s (symRep), trace moments / lem:onesite(iv), Casimir bound on 𝒟_D
#print axioms Kpz.Lax.symRep
#print axioms Kpz.Lax.symRep_star
#print axioms Kpz.Lax.tau_g
#print axioms Kpz.Lax.tau_gg
#print axioms Kpz.Lax.tau_QQ
#print axioms Kpz.Lax.GlRel.cas_deg_succ
#print axioms Kpz.Lax.GlRel.cas_bounds
-- `Kpz.Lax` (Kpz/CurrentBound): lem:create (a)-(c)
#print axioms Kpz.CurrentBound.create_deg
#print axioms Kpz.CurrentBound.create_a
#print axioms Kpz.CurrentBound.Frame.erase
#print axioms Kpz.LaxFamily.lax_create
#print axioms Kpz.LaxFamily.lax_idb
#print axioms Kpz.LaxFamily.laxFrame
#print axioms Kpz.CurrentBound.create_c
-- `Kpz.Lax` (Kpz/CurrentBound): lem:schur; prop:block, abstract frame (Steps 1-5)
#print axioms Kpz.CurrentBound.schur_test
#print axioms Kpz.CurrentBound.schur_hn
#print axioms Kpz.CurrentBound.Frame.PS_chan_PS
#print axioms Kpz.CurrentBound.Frame.block_bound
#print axioms Kpz.CurrentBound.Frame.diag_replace
#print axioms Kpz.CurrentBound.Frame.offdiag_bound
#print axioms Kpz.CurrentBound.Frame.step3
#print axioms Kpz.CurrentBound.Frame.Lw_le
#print axioms Kpz.CurrentBound.Frame.leak
#print axioms Kpz.CurrentBound.Frame.block_abstract
-- `Kpz.Lax` (Kpz/CurrentBound): concrete frame Fc, U(d) covariance, adjoint component
#print axioms Kpz.CurrentBound.Fc
#print axioms Kpz.CurrentBound.stdMU_ptr
#print axioms Kpz.Lax.MU.ptr_conj
#print axioms Kpz.CurrentBound.rhoA_symG
#print axioms Kpz.CurrentBound.chan_conj
#print axioms Kpz.CurrentBound.PS_conj
#print axioms Kpz.CurrentBound.Ac_chan
#print axioms Kpz.CurrentBound.Ac_PS
-- `Kpz.Lax` (Kpz/Lax): lem:coherent, eq:coherent, lem:coherent-channel, lem:adjoint-scalar,
-- prop:block for the concrete frame
#print axioms Kpz.Lax.gate_defect
#print axioms Kpz.Lax.coh_tele
#print axioms Kpz.Lax.Ec_mono
#print axioms Kpz.Lax.Ec_zs
#print axioms Kpz.Lax.Ec_cohv
#print axioms Kpz.Lax.ptrA_coh
#print axioms Kpz.Lax.Tc_coh
#print axioms Kpz.Lax.coh_channel
#print axioms Kpz.Lax.Ec_quart
#print axioms Kpz.Lax.EcM_hqh
#print axioms Kpz.Lax.Mc_adj
#print axioms Kpz.Lax.hH2_Fc
#print axioms Kpz.CurrentBound.block_Fc
-- every Lax family: lem:coherent-channel with lem:adjoint-scalar (projection onto fixed
-- matrices of the group), prop:block
#print axioms Kpz.LaxFamily.Rep.grp_fixed
#print axioms Kpz.LaxFamily.adGrp_fixed
#print axioms Kpz.LaxFamily.conjProj_le
#print axioms Kpz.LaxFamily.pair_trick
#print axioms Kpz.LaxFamily.coh_adj
#print axioms Kpz.LaxFamily.isCoh_of_nsq
#print axioms Kpz.LaxFamily.abs_cadj_lt
#print axioms Kpz.LaxFamily.chan_adj
#print axioms Kpz.LaxFamily.chan_iter_adj
#print axioms Kpz.LaxFamily.hH2_lax
#print axioms Kpz.LaxFamily.block_lax
#print axioms Kpz.CurrentBound.xcur_mem_Ac
#print axioms Kpz.CurrentBound.Pi_two_xcur
#print axioms Kpz.CurrentBound.nrmA_xcur
#print axioms Kpz.CurrentBound.prop_block
-- `Kpz.Lax`: lem:fresh (both maps)
#print axioms Kpz.CurrentBound.key_step
#print axioms Kpz.CurrentBound.fresh
#print axioms Kpz.CurrentBound.fresh'
-- lem:fejer, eq:telescope-G
#print axioms Kpz.CurrentBound.fejer_bound
#print axioms Kpz.LaxChain.LFibre.telescope
-- lem:seed, lem:improve, the Fejér step
#print axioms Kpz.LaxChain.LFibre.seed_bound
#print axioms Kpz.LaxChain.seed
#print axioms Kpz.LaxChain.LFibre.step
#print axioms Kpz.LaxChain.improve
-- thm:current, first part
#print axioms Kpz.LaxChain.attainable_of_one_lt
#print axioms Kpz.LaxChain.current_fibre
#print axioms Kpz.current
-- thm:current, endpoint bound eq:endpoint
#print axioms Kpz.LaxChain.step_explicit
#print axioms Kpz.LaxChain.seed_explicit
#print axioms Kpz.LaxChain.step_seq
#print axioms Kpz.LaxChain.endpoint_seq
#print axioms Kpz.LaxChain.endpoint_fibre
#print axioms Kpz.endpoint
-- thm:floor
#print axioms Kpz.LaxChain.LFibre.floor_abstract
#print axioms Kpz.hasSum_overlap
#print axioms Kpz.LaxChain.Dk_mul_norm_overlap
#print axioms Kpz.LaxChain.LFibre.floor_rat
#print axioms Kpz.LaxChain.floorRHS_toL
#print axioms Kpz.floor_exact
#print axioms Kpz.floorRHS_lower
#print axioms Kpz.floor
-- sec:spreading: lem:current-moments(vi), thm:freq-moments(iv), eq:departure-lower
#print axioms Kpz.first_tail
#print axioms Kpz.departure_upper
#print axioms Kpz.LaxChain.freq_moments_iv
#print axioms Kpz.departure_lower
-- lem:Xp-formula (p = 1), thm:bond (bounds on X₁), thm:spatial (p = 1)
#print axioms Kpz.LaxChain.Xp_formula
#print axioms Kpz.LaxChain.bond_exp
#print axioms Kpz.bond
-- kz:sec: cor:second-moment, lem:current-moments(vi) (first bound), kz:prop:dichotomy,
-- kz:thm:two-sided(i) at k = 0 and (ii), thm:superlinear
#print axioms Kpz.second_moment
#print axioms Kpz.ZeroMomentum.Rbar_tail
#print axioms Kpz.ZeroMomentum.dichotomy_zero_pos
#print axioms Kpz.ZeroMomentum.dichotomy_zero
#print axioms Kpz.ZeroMomentum.two_sided_zero
#print axioms Kpz.ZeroMomentum.second_moment_lower
#print axioms Kpz.ZeroMomentum.superlinear
-- `Kpz.Setting`, `Kpz.Rows`: ℋ = ℓ²(words), embedding of Alg_I, rows (lem:row-basic)
#print axioms Kpz.Setting.trace_fL
#print axioms Kpz.Setting.norm_emb
#print axioms Kpz.Setting.emb_ptr
#print axioms Kpz.Rows.Gate.bridge
#print axioms Kpz.Rows.symGate
#print axioms Kpz.Rows.Rg_eq_Rop
#print axioms Kpz.Rows.Gate.nrmA_TcU_le
#print axioms Kpz.Rows.TcU_zero
#print axioms Kpz.Rows.Gate.coef_eq
#print axioms Kpz.Rows.Gate.norm_Trow_le
#print axioms Kpz.Rows.Gate.row_def
#print axioms Kpz.Rows.Gate.Trow_Sh
#print axioms Kpz.Rows.Gate.Trow_one
#print axioms Kpz.Rows.Gate.TrowA_one
#print axioms Kpz.Rows.Gate.Trow_mem_Iic
#print axioms Kpz.Rows.Gate.EL_Trow
#print axioms Kpz.Rows.Gate.TrowA_mem_Ici
#print axioms Kpz.Rows.Gate.EL_TrowA
#print axioms Kpz.Rows.Gate.EL_Trow_pow
#print axioms Kpz.Rows.g_abstract
#print axioms Kpz.Rows.trace_jcur_Tb
#print axioms Kpz.Rows.trace_loc_Tb
#print axioms Kpz.Rows.inner_qv_qv
#print axioms Kpz.Rows.inner_qv_jv
#print axioms Kpz.Rows.inner_jv_jv
#print axioms Kpz.Rows.norm_xv
#print axioms Kpz.Rows.norm_ev
#print axioms Kpz.Rows.bco_eq
#print axioms Kpz.Rows.bvec_mem
#print axioms Kpz.Rows.norm_bvec_le
#print axioms Kpz.Rows.inner_emb_bvec
#print axioms Kpz.Rows.Trow_qv
#print axioms Kpz.Rows.inner_qv_bvec
#print axioms Kpz.Rows.inner_jv_bvec
#print axioms Kpz.Rows.inner_qv_Trow_qv
#print axioms Kpz.Rows.inner_ev_Trow_Sh_ev
#print axioms Kpz.Rows.inner_xv_Trow_Sh_ev
#print axioms Kpz.Rows.Gate.gap_TcU
#print axioms Kpz.Rows.Gate.gap_TcA
#print axioms Kpz.Rows.Gate.localize_step
#print axioms Kpz.Rows.Gate.localize_step_adj
#print axioms Kpz.Rows.Gate.EL_localize
#print axioms Kpz.Rows.norm_eq_of_local
#print axioms Kpz.Rows.Gate.Trow_unitary
#print axioms Kpz.Rows.Gate.Trow_isometry
#print axioms Kpz.Rows.Apx.prod
#print axioms Kpz.Rows.Apx.prodAdj
#print axioms Kpz.Rows.localize_products
#print axioms Kpz.Rows.localize_products_x
#print axioms Kpz.Rows.localize_products_S
#print axioms Kpz.Rows.eq_of_local
#print axioms Kpz.Rows.rows_commute
#print axioms Kpz.Rows.rows_commute_zero
#print axioms Kpz.Rows.rowsA_commute
#print axioms Kpz.CurrentBound.inner_column_vanish
#print axioms Kpz.CurrentBound.inner_column_local
#print axioms Kpz.Rows.TcU_cj
#print axioms Kpz.Rows.matR_TcU
#print axioms Kpz.Rows.matR_TcA
#print axioms Kpz.Rows.xv_mem_Rset
#print axioms Kpz.Rows.EL_mem_Rset
#print axioms Kpz.Rows.Trow_mem_Rset
#print axioms Kpz.Rows.TrowA_mem_Rset
#print axioms Kpz.Rows.noOneSite_of_Rset
#print axioms Kpz.Rows.lem_reality
#print axioms Kpz.Rows.localize_products_R
#print axioms Kpz.Rows.toMat_emb_tpv
#print axioms Kpz.Rows.padL_mul
#print axioms Kpz.Rows.padL_loc
#print axioms Kpz.Rows.toMat_Sh_xv
#print axioms Kpz.Rows.toMat_eq_padR
#print axioms Kpz.Rows.inner_column_colCoef
#print axioms Kpz.Rows.inner_column_colCoefM1
#print axioms Kpz.Rows.inner_column_colCoef_emb
#print axioms Kpz.Rows.inner_column_colCoefM1_emb
#print axioms Kpz.Rows.TcU_tp
#print axioms Kpz.Rows.TcA_tp
#print axioms Kpz.Setting.toMat_Gam
#print axioms Kpz.Setting.Gam_mem_HL
#print axioms Kpz.Setting.Gam_emb
#print axioms Kpz.Setting.GamE
#print axioms Kpz.Setting.inner_Gam
#print axioms Kpz.Setting.Gam_EL
#print axioms Kpz.Setting.Gam_Sh
#print axioms Kpz.Setting.Gam_Trow
#print axioms Kpz.Setting.Gam_TrowA
#print axioms Kpz.Setting.Gam_Trow_pow
#print axioms Kpz.Setting.Gam_TrowA_pow
#print axioms Kpz.Setting.inner_Trow_pow_Gam
#print axioms Kpz.Setting.Gam_qv
#print axioms Kpz.Setting.Gam_jv
#print axioms Kpz.Setting.Gam_xv
#print axioms Kpz.Setting.Gam_ev
#print axioms Kpz.Setting.inner_xv_Trow_pow_Sh_conj
#print axioms Kpz.Setting.exists_unitary_real_diag

-- `Kpz.Rows.Finite` (finite row estimates), the absorption and commutation theorems on `ℋ`, and
-- column and mixed discrepancies
#print axioms Kpz.Rows.Finite.row_powers
#print axioms Kpz.CurrentBound.pairing_eq
#print axioms Kpz.CurrentBound.colligation
#print axioms Kpz.CurrentBound.column
#print axioms Kpz.CurrentBound.one_row_input
#print axioms Kpz.CurrentBound.mixed_coef_le
#print axioms Kpz.CurrentBound.mixed_input
#print axioms Kpz.Rows.Finite.deg_eq_iSup
#print axioms Kpz.Rows.Finite.absorb_conjL
#print axioms Kpz.Rows.Finite.absorb_Tc
#print axioms Kpz.Rows.Finite.PieriPair.rll
#print axioms Kpz.Rows.Finite.RdI_unitary_gen
#print axioms Kpz.Rows.Finite.rows_commute
#print axioms Kpz.Rows.Finite.rowK_pair
#print axioms Kpz.Rows.Finite.rowK_pair_adj
#print axioms Kpz.Rows.Finite.continuity
#print axioms Kpz.Rows.Finite.charge_current_i
#print axioms Kpz.Rows.Finite.continuity_x
#print axioms Kpz.Rows.Finite.Tu_univ
#print axioms Kpz.Rows.Finite.TuAdj_univ
#print axioms Kpz.Rows.Finite.absorbBound_form
#print axioms Kpz.Rows.TcU_eq_Tu
#print axioms Kpz.Rows.TcA_eq_TuAdj
#print axioms Kpz.Rows.absorption
#print axioms Kpz.Rows.rowCommAt
#print axioms Kpz.Rows.padR_eq
#print axioms Kpz.Rows.inner_colCoef
#print axioms Kpz.Rows.inner_colCoefM1
#print axioms Kpz.Rows.column_disc
#print axioms Kpz.Rows.mixed_disc

-- `Kpz.Fibre` (translation fibres and fibre rows)
#print axioms Kpz.Fibre.hasFib_local
#print axioms Kpz.Fibre.norm_fib_sq_le
#print axioms Kpz.Fibre.norm_fibOp_le
#print axioms Kpz.Fibre.fibOp_mul
#print axioms Kpz.Fibre.fibOp_comm
#print axioms Kpz.Rows.fibred_row
#print axioms Kpz.Rows.Gate.Tf_unitary
#print axioms Kpz.Rows.Tf_comm
#print axioms Kpz.Fibre.overlap_fib
#print axioms Kpz.Fibre.window_e
#print axioms Kpz.Fibre.window_fib
#print axioms Kpz.CurrentBound.column_fib
#print axioms Kpz.CurrentBound.mixed_fib
#print axioms Kpz.CurrentBound.one_row_fib
#print axioms Kpz.Rows.localize_fib
#print axioms Kpz.Rows.localize_mixed_fib
#print axioms Kpz.Fibre.fibre_fields
#print axioms Kpz.Fibre.fibEquiv
#print axioms Kpz.Fibre.fibEquiv_apply
#print axioms Kpz.Fibre.hasSum_norm_comp_sq
#print axioms Kpz.Fibre.fiber_ip
#print axioms Kpz.Fibre.fiber_ip_op
#print axioms Kpz.Fibre.fiber_ip_local
#print axioms Kpz.Fibre.fiber_anchored
#print axioms Kpz.Fibre.plancherel_local
#print axioms Kpz.Fibre.FL_surjective
#print axioms Kpz.Fibre.fibL2
#print axioms Kpz.Fibre.fibL2_local
#print axioms Kpz.Fibre.integral_inner_fibL2
#print axioms Kpz.Fibre.fibL2_Sh
#print axioms Kpz.Fibre.fiber_anchored_L2

run_cmd do
  let env ← getEnv
  let mut decls : Array Name := #[]
  let mut modules : Nat := 0
  let mut theorems : Nat := 0
  for (modName, data) in env.header.moduleNames.zip env.header.moduleData do
    if modName.getRoot == `Kpz then
      modules := modules + 1
      for info in data.constants do
        decls := decls.push info.name
        if let .thmInfo _ := info then theorems := theorems + 1
  if modules < 2 || theorems == 0 then
    throwError "No project theorems were loaded."
  for path in ← System.FilePath.walkDir "Kpz" do
    if path.extension == some "lean" then
      let expected := (path.withExtension "").components.foldl Name.str Name.anonymous
      unless env.header.moduleNames.contains expected do
        throwError "Module was omitted from the aggregate build: {expected}"
  -- Check the statements as well as the proofs: a theorem parameter is invisible to an axiom audit.
  let concrete := decls.filter fun name =>
    let more := #[`Kpz.Transport.positive_fraction_of_critical_current, `Kpz.Transport.average_clock_all_rays,
      `Kpz.Transport.average_clock_log_rays, `Kpz.Transport.named_critical_clocks, `Kpz.Transport.current_charFun_lipschitz,
      `Kpz.Experiment.tendsto_open_trace_swap_chain, `Kpz.Experiment.tendsto_trace_swap_chain,
      `Kpz.Experiment.finiteTransfer_tendsto, `Kpz.Experiment.transferLaw_variance,
      `Kpz.Experiment.transferLaw_mean, `Kpz.Experiment.transferLaw_fourth,
      `Kpz.Experiment.transferLaw_symmetric, `Kpz.Experiment.finiteTransferLaw_symmetric,
      `Kpz.Experiment.finiteTransferRecord_symmetric, `Kpz.Experiment.finiteTransferRecord_marginal,
      `Kpz.Headline.swap_chain_three_halves]
    let physical := name.getPrefix == `Kpz.Main || more.contains name ||
      (name.getPrefix == `Kpz.Transport && (name.toString.startsWith "Kpz.Transport.momentum_" ||
          name.toString.startsWith "Kpz.Transport.physical_"))
    physical && (env.find? name).any (fun info => info.isTheorem)
  unless concrete.contains `Kpz.Main.second_moment do
    throwError "The concrete transport theorems were not loaded."
  let interfaces := #[`Kpz.Inputs.EndSym, `Kpz.Inputs.PieriRule, `Kpz.Fibre, `Kpz.Chain,
    `Kpz.ZeroMomentum.ChainZero]
  for decl in concrete do
    let constants := (← getConstInfo decl).type.getUsedConstants
    for interfaceName in interfaces do
      if constants.contains interfaceName then
        throwError "{decl} exposes {interfaceName} in its statement"
  logInfo m!"Checked the statements of {concrete.size} concrete chain theorems."
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut axioms : Array Name := #[]
  for decl in decls do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
      unless axioms.contains ax do axioms := axioms.push ax
  logInfo m!"Checked {theorems} theorem declarations in {modules} project modules. Transitive axioms: {axioms}"

-- dynamics on ℋ, `Kpz/Setting/`
#print axioms Kpz.Setting.Bond.U_add
#print axioms Kpz.Setting.Bond.inner_U
#print axioms Kpz.Setting.Bond.hasDerivAt_U
#print axioms Kpz.Setting.Bond.U_Sh
#print axioms Kpz.Setting.Bond.tendsto_UΛ
#print axioms Kpz.Rows.Trow_U
#print axioms Kpz.Rows.TrowA_U
#print axioms Kpz.Setting.tail_U
#print axioms Kpz.Setting.Bond.exists_decay
#print axioms Kpz.Setting.Rf_U
#print axioms Kpz.Setting.Bond.Kfun_qv
#print axioms Kpz.Setting.Bond.continuous_phi
#print axioms Kpz.Setting.Bond.phi_posdef
#print axioms Kpz.Setting.Bond.charFun_muB
#print axioms Kpz.Setting.Bond.Ik_extend
#print axioms Kpz.Fibre.charFun_withDensity_sq
#print axioms Kpz.Setting.Sk_ward
#print axioms Kpz.Setting.Bond.Sk_m1_cont
#print axioms Kpz.Setting.swapBond
#print axioms Kpz.Setting.chainData
#print axioms Kpz.Setting.Bond.U_mem_Hset
#print axioms Kpz.Setting.Bond.corr_real
#print axioms Kpz.Setting.ct_eq
#print axioms Kpz.Fibre.charFun_Sk_eq
#print axioms Kpz.Fibre.Sk_symm
#print axioms Kpz.Fibre.Sk_zero
#print axioms Kpz.Fibre.Ik_singleton_zero
#print axioms Kpz.Setting.Bond.ct_summable
#print axioms Kpz.Setting.ct_sum
#print axioms Kpz.Setting.ct_neg
#print axioms Kpz.Setting.Bond.Sk_fourier
-- assembly: `Kpz/Fibre/`, `Kpz/ZeroMomentum/` and `Kpz/Main.lean`
#print axioms Kpz.Inputs.SpecRes.union
#print axioms Kpz.Inputs.SpecRes.comm
#print axioms Kpz.Inputs.SpecRes.norm_V_sub_proj_le
#print axioms Kpz.Inputs.SpecRes.ward
#print axioms Kpz.Setting.Bond.fibred_U
#print axioms Kpz.Setting.Bond.uGroup_Uf
#print axioms Kpz.Fibre.Tf_Uf
#print axioms Kpz.Setting.Bond.inner_Uf
#print axioms Kpz.Fibre.tendsto_weak_deriv_ek
#print axioms Kpz.Fibre.ward_fib
#print axioms Kpz.Setting.Gam_U
#print axioms Kpz.Setting.Ik_conj
#print axioms Kpz.Fibre.xk_swap
#print axioms Kpz.Fibre.Tf_Pk
#print axioms Kpz.Fibre.fibre
#print axioms Kpz.Fibre.chain
#print axioms Kpz.Fibre.exists_concrete_chain
#print axioms Kpz.Main.current
#print axioms Kpz.Main.endpoint
#print axioms Kpz.Main.zero_momentum_current_mass_pos
#print axioms Kpz.Main.two_cuts_absolute
#print axioms Kpz.Main.explicit_rapidity_windows
#print axioms Kpz.Experiment.tendsto_open_trace_swap_chain
#print axioms Kpz.Main.weak_domain_wall_finite_trace
#print axioms Kpz.Main.measured_transport
#print axioms Kpz.Main.measured_transport_exponent
#print axioms Kpz.Experiment.finiteTransfer_tendsto
#print axioms Kpz.Experiment.transferLaw_variance
#print axioms Kpz.Experiment.measured_record_probability_and_sign
#print axioms Kpz.Experiment.finiteTransferRecord_symmetric
#print axioms Kpz.Experiment.finiteTransferRecord_marginal
#print axioms Kpz.Experiment.transferLaw_symmetric
#print axioms Kpz.Main.rescaled_measurement_limit
#print axioms Kpz.Main.measured_transfer_excludes_tails
#print axioms Kpz.Main.transport_exponents
#print axioms Kpz.Main.infinite_diffusion
#print axioms Kpz.Main.transport_limsups
#print axioms Kpz.Main.frequency_moment_limit
#print axioms Kpz.Main.bond_concentration
#print axioms Kpz.Main.late_current_sign
#print axioms Kpz.Transport.momentum_two_parameter
#print axioms Kpz.Transport.Scalar.scalar_model
#print axioms Kpz.Transport.Scalar.no_positive_fraction
#print axioms Kpz.Transport.positive_fraction_of_critical_current
#print axioms Kpz.Transport.departure_difference_triangular
#print axioms Kpz.Main.spatial_log_average
#print axioms Kpz.Transport.physical_single_clock
#print axioms Kpz.Main.physical_cut_identity
#print axioms Kpz.Transport.average_clock_all_rays
#print axioms Kpz.Main.frequency_window_and_moment_regimes
#print axioms Kpz.Transport.momentum_sharp_estimates
#print axioms Kpz.Main.exists_charge_with_transport_exponent
#print axioms Kpz.Main.truncated_second_moment_bounds
#print axioms Kpz.Main.frequency_moment_regimes
#print axioms Kpz.Main.floor_exact
#print axioms Kpz.Main.floor
#print axioms Kpz.Main.bond
#print axioms Kpz.Main.second_moment
-- `Kpz.ZeroMomentum`: `ChainZero`
#print axioms Kpz.Fibre.sig_far_le
#print axioms Kpz.Fibre.split
#print axioms Kpz.Chain.one_sub_Ckt_eq_kern
#print axioms Kpz.Chain.X2_eq_of_tendsto
#print axioms Kpz.Inputs.SpecRes.inner_proj_eq_zero
#print axioms Kpz.ZeroMomentum.eventually_integral_le_add
#print axioms Kpz.ZeroMomentum.continuous_integral_Ik
#print axioms Kpz.ZeroMomentum.row_good
#print axioms Kpz.ZeroMomentum.row_zero
#print axioms Kpz.ZeroMomentum.chainZero
#print axioms Kpz.ZeroMomentum.exists_concrete_chainZero
#print axioms Kpz.Main.second_moment_lower
#print axioms Kpz.Main.superlinear
-- `Kpz.Transport`: eq:cut-identity
#print axioms Kpz.Transport.U_qv_sub
#print axioms Kpz.Transport.tendsto_inner_Sh
#print axioms Kpz.Transport.norm_sum_dq_sq
#print axioms Kpz.Transport.norm_Nt_sq
#print axioms Kpz.Transport.cut_identity
#print axioms Kpz.Main.cut_identity
#print axioms Kpz.Main.bond_variance
-- sec:hidden: lem:hidden (the hidden density as the limit of its local approximants)
#print axioms Kpz.Singlet.hiddenDensity
#print axioms Kpz.Singlet.avg_evtLoc
#print axioms Kpz.Singlet.sigmaR_sub_sigma_sq_le
#print axioms Kpz.Singlet.adB_sigma_pair
#print axioms Kpz.Singlet.graphK_aHid
#print axioms Kpz.Singlet.norm_jHid_sq
#print axioms Kpz.Singlet.inner_jHid
-- sec:hidden: lem:anchored and eq:VE (the fibre generators, K_± and the Euler velocity operator)
#print axioms Kpz.Singlet.isSelfAdjoint_genP
#print axioms Kpz.Singlet.norm_Kp_le
#print axioms Kpz.Singlet.norm_Km_le
#print axioms Kpz.Singlet.isSelfAdjoint_Kfib
#print axioms Kpz.Singlet.isGen_fib_iff
#print axioms Kpz.Singlet.isGen_fibK
#print axioms Kpz.Singlet.isGen_aHid
#print axioms Kpz.Singlet.isSelfAdjoint_Kd
#print axioms Kpz.Singlet.norm_Bk_sub_le
#print axioms Kpz.Singlet.aK_mem_kerK0
#print axioms Kpz.Singlet.Kd_aHid
#print axioms Kpz.Singlet.VE_aHid
-- sec:hidden: lem:euler (the Euler limit)
#print axioms Kpz.Singlet.IsGen.hasDerivAt_apply
#print axioms Kpz.Singlet.exists_isGen_near
#print axioms Kpz.Singlet.tendsto_euler_abstract
#print axioms Kpz.Singlet.euler_limit
-- sec:hidden: eq:dB and thm:hidden (hidden transfer and the coefficient d_B)
#print axioms Kpz.Singlet.fibL2_U_Kf
#print axioms Kpz.Singlet.hidV_eq
#print axioms Kpz.Singlet.integral_brillouin_scale
#print axioms Kpz.Singlet.tendsto_window_Dk
#print axioms Kpz.Singlet.integral_ker_eq
#print axioms Kpz.Singlet.integral_two_sub_two_cos_div_sq
#print axioms Kpz.Singlet.uGroup_expOp
#print axioms Kpz.Singlet.integral_sq_le_of_norm_sub_le
#print axioms Kpz.Singlet.isSelfAdjoint_VE
#print axioms Kpz.Singlet.charFun_muA
#print axioms Kpz.Singlet.muA_real_univ
#print axioms Kpz.Singlet.integrable_abs_muA
#print axioms Kpz.Singlet.integral_euler_eq
#print axioms Kpz.Singlet.tendsto_hidV
#print axioms Kpz.Singlet.dB_le
#print axioms Kpz.Singlet.diffCoef_le
-- sec:singlet-gauss: lem:height (the height function)
#print axioms Kpz.Singlet.height_second_diff
#print axioms Kpz.Singlet.height_zero
#print axioms Kpz.Singlet.chi_mul_height_zero
#print axioms Kpz.Singlet.height_neg
#print axioms Kpz.Singlet.re_inner_qv_Nt
#print axioms Kpz.Singlet.norm_Nt_add_cutCharge_sq
#print axioms Kpz.Singlet.singlet_norm_Nt_add_cutCharge_sq
#print axioms Kpz.Singlet.pairAvg_sq_sub_diagonal
#print axioms Kpz.Singlet.hs_gauge_cut
#print axioms Kpz.Singlet.qL_toNat_eq
#print axioms Kpz.Singlet.tendsto_pairAvg_cut_sq
#print axioms Kpz.Singlet.tlH_submatrix_revCfg
#print axioms Kpz.Singlet.pairAvg_cut_neg
#print axioms Kpz.Singlet.singlet_height_neg
#print axioms Kpz.Singlet.singlet_ct_neg
-- sec:singlet: lem:overlap (vanishing and the values for the Busemann function)
#print axioms Kpz.Singlet.overlap_eq_zero
#print axioms Kpz.Singlet.tl_mul_tl_apply_self
#print axioms Kpz.Singlet.busemann_push
#print axioms Kpz.Singlet.sum_busemann_push
#print axioms Kpz.Singlet.avg_busemann
#print axioms Kpz.Singlet.overlap_busemann_left
#print axioms Kpz.Singlet.overlap_busemann_right
#print axioms Kpz.Singlet.overlap_busemann_cur
-- sec:singlet: lem:energy-current (ii), (iii) (partial traces and orthogonality)
#print axioms Kpz.Singlet.ptr_bond_left
#print axioms Kpz.Singlet.ptr_bond_right
#print axioms Kpz.Singlet.ptr_energyCurrent_left
#print axioms Kpz.Singlet.ptr_energyCurrent_right
#print axioms Kpz.Singlet.ptr_cc_left
#print axioms Kpz.Singlet.ptr_cc_right
#print axioms Kpz.Singlet.ptr_bond_sub_left
#print axioms Kpz.Singlet.ptr_bond_sub_right
#print axioms Kpz.Singlet.trace_cm_orth
#print axioms Kpz.Singlet.bond_sub_orth
#print axioms Kpz.Singlet.cc_orth
-- sec:rows, lem:row-powers and lem:fresh for an arbitrary gate (stacked registers)
#print axioms Kpz.Rows.Gate.TcU_stack
#print axioms Kpz.Rows.Gate.TcU_pow
#print axioms Kpz.Rows.fresh_core
#print axioms Kpz.Rows.FreshC.stack
#print axioms Kpz.Rows.Gate.pow_fresh
#print axioms Kpz.Rows.lax_freshC
-- sec:current, lem:column for one row of an arbitrary gate
#print axioms Kpz.Rows.Gate.pairing_eq
#print axioms Kpz.Rows.Gate.spect
#print axioms Kpz.Rows.Gate.lam_bound
#print axioms Kpz.Rows.Gate.column
-- sec:singlet: lem:energy-current (i) on the infinite chain; lem:anchored and eq:VE for Ẽ
#print axioms Kpz.Singlet.Kfun_enV
#print axioms Kpz.Singlet.enV_mem_Kf
#print axioms Kpz.Singlet.ccV_mem_Kf
#print axioms Kpz.Singlet.ebV_mem_Kf
#print axioms Kpz.Singlet.isGen_enK
#print axioms Kpz.Singlet.enK_mem_kerK0
#print axioms Kpz.Singlet.Kd_enK
#print axioms Kpz.Singlet.norm_enK_sq
#print axioms Kpz.Singlet.norm_two_ebK_sub_ccK_sq
-- sec:hidden: thm:hidden, lower bound (lem:overlap on the infinite chain, spectral inequalities)
#print axioms Kpz.Singlet.inner_adB_dvec_enV
#print axioms Kpz.Singlet.inner_jHid_enV
#print axioms Kpz.Singlet.inner_VE_aK_enK
#print axioms Kpz.Singlet.norm_inner_self_le
#print axioms Kpz.Singlet.two_re_inner_le
#print axioms Kpz.Singlet.integral_abs_sm_le
#print axioms Kpz.Singlet.le_dB
#print axioms Kpz.Singlet.le_diffCoef
-- sec:singlet: lem:colour-chain (conditional law and eq:colour-variance along a branch)
#print axioms Kpz.Singlet.Branch.pairW_eq
#print axioms Kpz.Singlet.Branch.sum_word
#print axioms Kpz.Singlet.statW_eq
#print axioms Kpz.Singlet.Branch.seg_sq_eq
#print axioms Kpz.Singlet.sum_pow_dist_eq
#print axioms Kpz.Singlet.Branch.seg_sq_bounds
-- sec:singlet: thm:singlet-transfer (moments of every order)
#print axioms Kpz.Singlet.pairAvg_rpow_le
#print axioms Kpz.Singlet.singlet_transfer_rpow
-- lem:column and the fibre of the current for the row of any gate; prop:one-row for Lax families
#print axioms Kpz.Rows.Gate.column_pow
#print axioms Kpz.Rows.Gate.norm_inner_pow_anchor_le
#print axioms Kpz.LaxFamily.cur_mem_adjC
#print axioms Kpz.LaxFamily.lax_TcU_iter_le
#print axioms Kpz.LaxFamily.lax_one_row
-- sec:singlet: lem:overlap on the infinite chain (every vector; vanishing; limits)
#print axioms Kpz.Singlet.inner_adB_enV_left
#print axioms Kpz.Singlet.inner_adB_enV_right
#print axioms Kpz.Singlet.inner_adB_enV_far
#print axioms Kpz.Singlet.inner_adB_dvec_enV_eq_zero
#print axioms Kpz.Singlet.inner_adB_enV_eq_zero_of_tendsto
-- sec:singlet: lem:TL (trace values)
#print axioms Kpz.Singlet.trace_bond
#print axioms Kpz.Singlet.trace_bond_mul_succ
-- cor:mixed for every Lax family; thm:lax-family (Part I for every Lax family); thm:wedge
#print axioms Kpz.LaxFamily.isStd_Pi_two_bondOp
#print axioms Kpz.LaxFamily.lax_near_block
#print axioms Kpz.LaxFamily.lax_mixed_fib
#print axioms Kpz.LaxFamily.block_consts
#print axioms Kpz.LaxFamily.lax_mixed
#print axioms Kpz.LaxFamily.lax_chain
#print axioms Kpz.LaxFamily.lax_current
#print axioms Kpz.LaxFamily.lax_endpoint
#print axioms Kpz.LaxFamily.lax_floor_exact
#print axioms Kpz.LaxFamily.lax_floor
#print axioms Kpz.LaxFamily.lax_freq_moments_iv
#print axioms Kpz.LaxFamily.lax_freq_tail_iii
#print axioms Kpz.LaxFamily.lax_spatial
#print axioms Kpz.LaxFamily.lax_second_moment
#print axioms Kpz.LaxFamily.lax_bond
#print axioms Kpz.LaxFamily.partOne_of_consts
#print axioms Kpz.LaxFamily.wedge_partOne
#print axioms Kpz.LaxFamily.wedge_partOne_exists
#print axioms Kpz.LaxFamily.perm_partOne
#print axioms Kpz.Rep.exists_log_unitary
#print axioms Kpz.Rep.exists_expI_eq
#print axioms Kpz.LaxFamily.Zof_comm_grp
#print axioms Kpz.LaxFamily.Rep.lc_injective
#print axioms Kpz.LaxFamily.Rep.act_injective
#print axioms Kpz.LaxFamily.Rep.lc_eq_act_of_herm
#print axioms Kpz.LaxFamily.Rep.grp_conj_transfer
#print axioms Kpz.LaxFamily.R6_conj
#print axioms Kpz.LaxFamily.exists_grp_diag
#print axioms Kpz.LaxFamily.IsLaxFamily.of_conj
#print axioms Kpz.LaxFamily.exists_conj_diag
#print axioms Kpz.Setting.AnalyticGen.U_congr
#print axioms Kpz.Setting.padL_one
#print axioms Kpz.Setting.Bond.U_eq_of_shift
#print axioms Kpz.Setting.Bond.xv_eq_of_shift
#print axioms Kpz.Setting.Bond.ct_eq_of_shift
#print axioms Kpz.Setting.Bond.Ik_eq_of_shift
#print axioms Kpz.Setting.Bond.Sk_eq_of_shift
#print axioms Kpz.LaxFamily.wedgeXX_dual
#print axioms Kpz.LaxFamily.wedgeBond_dual
#print axioms Kpz.LaxFamily.toCfg_swapM
#print axioms Kpz.LaxFamily.wedge_dual
#print axioms Kpz.LaxFamily.wedge_dual_transport_exponents
#print axioms Kpz.LaxFamily.wedge_dual_superlinear
#print axioms Kpz.LaxFamily.wedge_dual_unitary
#print axioms Kpz.LaxFamily.wedge_dual_colour
-- sec:singlet-gauss: lem:projection, moments of R_l - vl, trace state of the open chain,
-- lem:chf, lem:block-clt
#print axioms Kpz.Singlet.projP_add_projB
#print axioms Kpz.Singlet.tdist_sub_projP
#print axioms Kpz.Singlet.avg_projB_tail
#print axioms Kpz.Singlet.avg_projB_pow_le
#print axioms Kpz.Singlet.avg_dep_pow_le
#print axioms Kpz.Singlet.pairAvg_depDiff_rpow_le
#print axioms Kpz.TraceState.IsLoc.commute
#print axioms Kpz.TraceState.tau_mul_of_disjoint
#print axioms Kpz.TraceState.n2_expI_sub_le
#print axioms Kpz.TraceState.norm_tau_expI_sub_le
#print axioms Kpz.TraceState.norm_tau_twist_sub_le
#print axioms Kpz.TraceState.norm_tau_expI_pair_sub_le
#print axioms Kpz.TraceState.cocycle_unitary
#print axioms Kpz.TraceState.norm_sub_le_of_cocycle
#print axioms Kpz.TraceState.hs_sum_le
#print axioms Kpz.TraceState.block_clt_bound
#print axioms Kpz.TraceState.block_clt
-- sec:singlet-gauss: lem:height (iii) with the rate
#print axioms Kpz.Singlet.abs_sqrt_cutVar_succ_sub_le
#print axioms Kpz.Singlet.abs_sqrt_height_sub_le
-- sec:singlet-gauss: lem:markov-clt
#print axioms Kpz.Singlet.Colour.cE_qq
#print axioms Kpz.Singlet.Colour.norm_avg_decouple_le
#print axioms Kpz.Singlet.Colour.norm_block_chf_sub_le
#print axioms Kpz.Singlet.Colour.norm_chf_sub_le
#print axioms Kpz.Singlet.Colour.chf_err_le
#print axioms Kpz.Singlet.Colour.tendsto_chf
#print axioms Kpz.Singlet.Colour.charFun_lawS
#print axioms Kpz.Singlet.Colour.tendsto_lawS
-- sec:singlet-gauss: lem:twist (i)
#print axioms Kpz.Singlet.conj_tlH_two
#print axioms Kpz.Singlet.conj_tlH_one
#print axioms Kpz.Singlet.pairE_eq_tau
#print axioms Kpz.Singlet.pairE_twist_two
#print axioms Kpz.Singlet.pairE_twist_one
-- sec:spreading and sec:clocks for every regular chain; lem:symmetries, lem:charge-indep, lem:ward and thm:wall (i)
-- for every setting; thm:lax-family
#print axioms Kpz.LaxChain.LChain.Regular.continuous_integral
#print axioms Kpz.Setting.Bond.current_even_moment_bound
#print axioms Kpz.Setting.Bond.regular
#print axioms Kpz.Transport.swap_regular
#print axioms Kpz.LaxChain.current_annulus
#print axioms Kpz.LaxChain.current_inverse_endpoint
#print axioms Kpz.LaxChain.freq_moment_log_limit
#print axioms Kpz.LaxChain.freq_moment_limit
#print axioms Kpz.LaxChain.freq_moment_regimes
#print axioms Kpz.LaxChain.freq_scaling_rigidity
#print axioms Kpz.LaxChain.spatial_log_average
#print axioms Kpz.LaxChain.momentum_clock_all_times
#print axioms Kpz.LaxChain.momentum_clock_critical_growth
#print axioms Kpz.Setting.Bond.Rf_U
#print axioms Kpz.Setting.Bond.ct_even
#print axioms Kpz.Setting.Bond.ct_neg
#print axioms Kpz.Setting.Bond.Sk_symm
#print axioms Kpz.Setting.Bond.hasDerivAt_Uf_ek
#print axioms Kpz.Fibre.hasDerivAt_Uf_ek
#print axioms Kpz.Setting.Bond.Gam_U
#print axioms Kpz.LaxFamily.corrMat_scalar
#print axioms Kpz.LaxFamily.charge_indep
#print axioms Kpz.LaxFamily.Sk_charge_indep
#print axioms Kpz.LaxFamily.Ik_charge_indep
#print axioms Kpz.LaxFamily.setting_symmetries
#print axioms Kpz.LaxFamily.setting_ward
#print axioms Kpz.LaxFamily.setting_wall
#print axioms Kpz.LaxFamily.lax_regular
#print axioms Kpz.LaxFamily.lax_current_annulus
#print axioms Kpz.LaxFamily.lax_current_inverse_endpoint
#print axioms Kpz.LaxFamily.lax_freq_moments_i
#print axioms Kpz.LaxFamily.lax_freq_moment_regimes
#print axioms Kpz.LaxFamily.lax_freq_tail_ii
#print axioms Kpz.LaxFamily.lax_freq_scaling_rigidity
#print axioms Kpz.LaxFamily.lax_log_average
#print axioms Kpz.LaxFamily.lax_clocks_i
#print axioms Kpz.LaxFamily.lax_clocks_ii
#print axioms Kpz.LaxFamily.lax_clocks_iii
#print axioms Kpz.LaxFamily.lax_clocks_iii_growth
#print axioms Kpz.LaxFamily.lax_wall_i
-- sec:singlet-gauss: lem:twist (ii)
#print axioms Kpz.Singlet.twEv_congr
#print axioms Kpz.Singlet.avg_not_twEv
#print axioms Kpz.Singlet.stepS_eq_sigN
#print axioms Kpz.Singlet.n2_stepS_sub_sigN_sq
#print axioms Kpz.Singlet.n2_twistD_sub_twistR_sq
-- sec:singlet-gauss: lem:factorize
#print axioms Kpz.Singlet.lieb_robinson_core
#print axioms Kpz.Singlet.lr_window_core
#print axioms Kpz.Singlet.norm_coc_tlH_sub_win_le
#print axioms Kpz.Singlet.factorize
#print axioms Kpz.Singlet.translate
-- lem:wedge-dual: the group form, the automorphism Ad U, finite volume and the results of Part I
#print axioms Kpz.LaxFamily.wedge_dual_unitary
#print axioms Kpz.LaxFamily.wedge_dual_SU
#print axioms Kpz.LaxFamily.grp_conj_bar
#print axioms Kpz.LaxFamily.wedge_dual_gauge
#print axioms Kpz.LaxFamily.wedge_dual_colour
#print axioms Kpz.LaxFamily.wedge_dual_current_zero
#print axioms Kpz.LaxFamily.wedge_dual_transfer_law
#print axioms Kpz.LaxFamily.wedge_dual_wall_strength
#print axioms Kpz.Setting.Bond.UΛ_eq_of_shift
#print axioms Kpz.Setting.Bond.frameTransfer_eq_of_shift
#print axioms Kpz.Experiment.bondTransferLaw_eq_of_shift
