import Kpz.Profile.ScatterGaugeDyadicVector
import Kpz.Profile.JetSolution

/-!
# Current vectors of the fundamental permutation chain

The squared cut error is of order ε^(1/3), uniformly for two
macroscopic arguments of size ε^(-1/32). This estimate applies both
to the Green exponential and to a random product of signed rows,
including the expectation taken before the squared distance.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Cut.JointRows
open Scatter Scatter.Cell Gauge

variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N x t k K B R H L δ u v A : ℝ}
  {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {ν : Measure X} [IsProbabilityMeasure ν] {r : ℝ≥0}
  {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {F : ℝ × Ω → X → ℂ}
  {Z : ℝ × Ω → PhaseState} {μ : Measure PhaseState} [IsProbabilityMeasure μ]
variable {C : Cutoff} [NeZero (d-1)] (J : JointRows hS q Q κ)

variable {J} {M D : ℝ}

theorem Continuation.agree_band (V : J.Continuation) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, ∀ (C : Cutoff) (j : Fin 2) (M : ℝ),
      V.realRows.band C j M p = J.band C j M p := by
  have ha : ∀ᵐ p ∂brillouin ⊗ₘ κ, ∀ᵐ r ∂rowMeasure d, V.realRows.phase p r = J.phase p r := by
    apply (Measure.ae_ae_comm (p := fun p r => V.realRows.phase p r = J.phase p r)
      (measurableSet_eq_fun V.realRows.measurable_phase J.measurable_phase)).mpr
    exact .of_forall fun r => (V.agree r.1 r.2).mono fun _ h => congrArg Complex.im h
  filter_upwards [ha] with p hp C j M
  exact integral_congr_ae (hp.mono fun r hr => congrArg (density C j M r * ·) hr)

theorem Physical.derivative_estimate (hJ : J.Physical) (hP : S.h = swapM)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0) (C : Cutoff) :
    J.DerivativeEstimate C := by
  let V := J.continuation hh ht
  obtain ⟨L,hL,h⟩ := (V.harmonic hJ hP ht).derivative S.two_le hh ht hq C
  refine ⟨L,hL,?_⟩
  filter_upwards [h] with N hN M hm hm'
  filter_upwards [hN M hm hm',Measure.ae_ae_of_ae_compProd V.agree_band] with k hk hb hlow
  constructor
  · refine le_trans (le_of_eq ?_) (hk hlow).space
    exact integral_congr_ae (hb.mono fun z hz => congrArg (fun y => |-k-y|) (hz C 0 M).symm)
  · refine le_trans (le_of_eq ?_) (hk hlow).time
    exact integral_congr_ae (hb.mono fun z hz => congrArg (fun y => |J.ω (k,z)-y|) (hz C 1 M).symm)

theorem Physical.current_vectors (hJ : J.Physical) (hP : S.h = swapM)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0)
    (hb : UniformBounds C d B) :
    ∃ A : ℝ, 0 < A ∧ ∀ M : ℝ, 0 ≤ M → ∃ D : ℝ, 0 < D ∧ J.VectorApproximation C B M A D := by
  exact (hJ.derivative_estimate hP hh ht hq C).vectors hb hh ht hq

theorem VectorApproximation.vector (h : J.VectorApproximation C B M A D)
    (he : 0 < ε) (hu : ε < 1/4) (hn : ε^(-A) ≤ N)
    (hx : |x| ≤ M*ε^(-(1/32:ℝ))) (ht : |t| ≤ M*ε^(-(1/32:ℝ))) :
    Integrable (cutDensity (J.dynamics N x t) (J.bandDynamics C N ε x t)) (brillouin ⊗ₘ κ) ∧
    cutVariance N κ (J.dynamics N x t) (J.bandDynamics C N ε x t) ≤ 4*D*ε^(1/3:ℝ) ∧
    ∃ w : Cell.Window C d B ε N,
      Integrable (cutDensity (J.dynamics N x t) (J.windowMean w.bounds he N x t)) (brillouin ⊗ₘ κ) ∧
      cutVariance N κ (J.dynamics N x t) (J.windowMean w.bounds he N x t) ≤ 2*D*ε^(1/3:ℝ) := by
  obtain ⟨w,hw⟩ := h ε he hu N hn x t hx ht
  rw [mul_assoc,mul_assoc 2]
  exact ⟨hw.band_integrable,hw.band,w,hw.mean_integrable,hw.mean⟩

theorem VectorApproximation.bounded_times (h : J.VectorApproximation C B M A D)
    (hM : 0 ≤ M) (he : 0 < ε) (hu : ε < 1/4) :
    ∀ᶠ N : ℝ in atTop, ∀ x t : ℝ, |x| ≤ M → |t| ≤ M →
      cutVariance N κ (J.dynamics N x t) (J.bandDynamics C N ε x t) ≤ 4*D*ε^(1/3:ℝ) := by
  have h₁ : 1 ≤ ε^(-(1/32:ℝ)) := by
    rw [Real.rpow_neg_eq_inv_rpow]
    exact one_le_rpow ((one_le_inv₀ he).mpr (by linarith)) (by norm_num)
  have h₂ := le_mul_of_one_le_right hM h₁
  filter_upwards [eventually_ge_atTop (ε^(-A))] with N hn x t hx ht
  exact (h.vector he hu hn (hx.trans h₂) (ht.trans h₂)).2.1

theorem Physical.band_approximation (hJ : J.Physical) (hP : S.h = swapM)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0) (C : Cutoff) :
    ∃ A : ℝ, 0 < A ∧ ∀ M : ℝ, 0 ≤ M → ∃ D : ℝ, 0 < D ∧
      ∀ ε : ℝ, 0 < ε → ε < 1/4 → ∀ N : ℝ, ε^(-A) ≤ N →
        ∀ x t : ℝ, |x| ≤ M*ε^(-(1/32:ℝ)) → |t| ≤ M*ε^(-(1/32:ℝ)) →
          Integrable (cutDensity (J.dynamics N x t) (J.bandDynamics C N ε x t)) (brillouin ⊗ₘ κ) ∧
          cutVariance N κ (J.dynamics N x t) (J.bandDynamics C N ε x t) ≤ D*ε^(1/3:ℝ) := by
  obtain ⟨B,hb⟩ := uniform_bounds C (NeZero.one_le : 1 ≤ d)
  obtain ⟨A,ha,h⟩ := hJ.current_vectors hP hh ht hq hb
  refine ⟨A,ha,?_⟩
  intro M hM
  obtain ⟨D,hd,hD⟩ := h M hM
  refine ⟨4*D,by positivity,?_⟩
  intro ε he hu N hn x t hx ht
  have hr := hD.vector he hu hn hx ht
  exact ⟨hr.1,hr.2.1⟩

end Kpz.Profile.Cut.JointRows
