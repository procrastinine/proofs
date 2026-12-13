import Kpz.Profile.ScatterGaugeMoment

/-!
# Integrating the approximation error of a current vector

Momentum near the origin is controlled by the two quadratic costs.
Outside that interval we use the first moment of the discrepancy and
the real loss. The high-momentum tail is uniform in the list law.
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge
open Scatter Cut

variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N C x t k K : ℝ}
  {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {ν : Measure X} [IsProbabilityMeasure ν] {r : ℝ≥0}
  {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {F : ℝ × Ω → X → ℂ}
  {Z : ℝ × Ω → PhaseState} {μ : Measure PhaseState} [IsProbabilityMeasure μ]

def conditionalError (κ : Kernel ℝ Ω) [IsMarkovKernel κ] (Z : ℝ × Ω → PhaseState) (N x t k : ℝ) :=
  ∫ z, errorAngle N x t k z ∂(phaseLaw κ Z k : Measure PhaseState)

lemma conditionalError_eq (hZ : Measurable Z) (κ : Kernel ℝ Ω) [IsMarkovKernel κ]
    (N x t k : ℝ) :
    conditionalError κ Z N x t k = ∫ z, errorAngle N x t k (Z (k,z)) ∂κ k := by
  have hm : Measurable (fun w => Z (k,w)) := hZ.comp measurable_prodMk_left
  rw [conditionalError,phaseLaw_apply,integral_map hm.aemeasurable
    (by unfold errorAngle chargeAngle bandAngle;fun_prop)]

lemma conditionalError_measurable (hZ : Measurable Z) (κ : Kernel ℝ Ω) [IsMarkovKernel κ]
    (N x t : ℝ) : Measurable (conditionalError κ Z N x t) := by
  change Measurable fun k => conditionalError κ Z N x t k
  simp_rw [conditionalError_eq hZ]
  have hm : StronglyMeasurable (fun p : ℝ × Ω => errorAngle N x t p.1 (Z p)) := by
    unfold errorAngle chargeAngle bandAngle
    fun_prop
  exact hm.integral_kernel_prod_right.measurable

lemma scaled_estimate {A : ℝ} {g : ℝ → ℝ} (hn : 1 ≤ N) (hK : 1 ≤ K)
    (hK' : K ≤ N^(1/10:ℝ)) (he : 0 < ε) (ha : 1 ≤ A)
    (hg : Measurable g)
    (hc : ∀ᵐ p ∂brillouin, |g p| ≤ 4 ∧ (|p| ≤ K/N^2 →
      |g p| ≤ A*N^4*ε*log (2*N)^7*Dk p^2 + A/N^27 ∧
      |g p| ≤ A*N^6*Dk p^2)) :
    Integrable (fun p => g p / Dk p^2) brillouin ∧
    (∫ p, g p / Dk p^2 ∂brillouin)/N^2 ≤
      21*A*(K⁻¹ + K*ε*log (2*N)^7) := by
  have hi : Integrable (fun p => 0/Dk p^2) brillouin := by simp
  have hp := zero_lt_one.trans_le hn
  have hk := zero_lt_one.trans_le hK
  have hA := zero_lt_one.trans_le ha
  have hl := log_pos (show 1 < 2*N by linarith)
  have h' : ∀ᵐ p ∂brillouin, |0-g p| ≤ 4 ∧ (|p| ≤ K/N^2 →
      |0-g p| ≤ A*N^4*ε*log (2*N)^7*Dk p^2 + A/N^27 ∧
      |0-g p| ≤ A*N^6*Dk p^2) := by simpa only [zero_sub,abs_neg] using hc
  have hi' := (phase_zone_error (r := K/N^2) (h := 1/N^12) (A := A*N^4*ε*log (2*N)^7)
    (B := A*N^6) (e := A/N^27) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hi hg.aemeasurable h').1
  have hb := scaled_zone_error hn hK hK' he ha hi hg.aemeasurable h'
  simp only [zero_div,integral_zero,zero_sub,abs_neg] at hb
  exact ⟨hi',(le_abs_self _).trans hb⟩

def vectorBudget (C N ε x t K : ℝ) :=
  21*vectorConstant C x t*(K⁻¹ + K*ε*log (2*N)^7)

theorem vector_cost (hZ : Measurable Z)
    (hl : ∀ᵐ k ∂brillouin, ∀ᵐ z ∂(phaseLaw κ Z k : Measure PhaseState), 0 ≤ z.2.2.2)
    (hd : 2 ≤ d) (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (hC : 0 < C) (hn : 1 ≤ N) (hε : 0 < ε) (hu : ε ≤ 1) (hlog : 1 ≤ log (2*N))
    (hK : 1 ≤ K) (hK' : K ≤ N^(1/10:ℝ))
    (hs : ∀ᵐ k ∂brillouin, |k| ≤ N^(-2+1/10:ℝ) →
      PhaseMoments q C N ε x t k (phaseLaw κ Z k)) :
    Integrable (fun k => conditionalError κ Z N x t k / Dk k^2) brillouin ∧
    (∫ k, conditionalError κ Z N x t k / Dk k^2 ∂brillouin)/N^2 ≤
      vectorBudget C N ε x t K := by
  have hN := zero_lt_one.trans_le hn
  refine scaled_estimate hn hK hK' hε (vectorConstant_ge hC _ _)
    (conditionalError_measurable hZ κ _ _ _) ?_
  filter_upwards [hl,hs,ae_brillouin_Dk,phase_quotient_bound hd hh h₀ ht (x*N^2) (t*N^3)]
    with p hl' hs' hD hf
  refine ⟨(errorAngle_mean hl' N x t p).trans (by norm_num : (2:ℝ) ≤ 4),fun hp => ?_⟩
  have ha : |p| ≤ N^(-2+1/10:ℝ) := by
    apply hp.trans
    rw [div_le_iff₀ (sq_pos_of_pos hN), ← Real.rpow_natCast N 2, ← Real.rpow_add hN]
    norm_num
    exact hK'
  exact ⟨discrepancy_uniform (hs' ha) hl' hC hN hε hlog,
    errorAngle_quadratic (hs' ha) hl' hh h₀ ht hC hn hu hD hf⟩

end Kpz.Profile.Gauge
