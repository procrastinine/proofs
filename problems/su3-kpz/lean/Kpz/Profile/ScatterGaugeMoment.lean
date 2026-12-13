import Kpz.Profile.ScatterGaugeCost

/-!
# A conditional estimate of the vector error at small momentum

The current discrepancy gives a first-moment estimate. Very close
to zero the two separate costs give a bound with an exact quadratic
zero, which keeps division by the dispersion integrable.
-/
noncomputable section
set_option linter.unusedSectionVars false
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

lemma errorAngle_quadratic (h : PhaseMoments q C N ε x t k μ)
    (hl : ∀ᵐ z ∂μ, 0 ≤ z.2.2.2)
    (hh : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0)
    (hC : 0 < C) (hn : 1 ≤ N) (hu : ε ≤ 1) (hD : 0 < Dk k)
    (hf : ‖(1 - cos (x*N^2*k) * chargeCos q k (t*N^3)) / Dk k^2‖ ≤
      2*(x*N^2)^2 + (t*N^3)^2) :
    |∫ z, errorAngle N x t k z ∂μ| ≤ (6+4*C)*(1+|x|+|t|)^2*N^6*Dk k^2 := by
  let f := fun z : PhaseState => 1-cos (chargeAngle N x t k z)
  let g := fun z : PhaseState => 1-exp (-z.2.2.2)*cos (bandAngle x t z)
  have hi : Integrable f μ :=
    (integrable_const _).sub (cosine_integrable (by unfold chargeAngle;fun_prop))
  have hj : Integrable g μ := by
    refine Integrable.of_bound (by unfold g bandAngle; fun_prop) 2 ?_
    filter_upwards [hl] with z he
    rw [Real.norm_eq_abs]
    exact (damped_pointwise _ he).1
  have he : (∫ z, f z ∂μ) = 1 - cos (x*N^2*k) * chargeCos q k (t*N^3) := by
    rw [←phase_conditioned hh h₀ ht,← h.marginal,
      integral_map measurable_fst.aemeasurable (by fun_prop)]
    rfl
  have hg := (le_abs_self _).trans (h.quadratic hl hC hn hu)
  change (∫ z, g z ∂μ) ≤ _ at hg
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hi.const_mul 2).add (hj.const_mul 2)) ?_).trans ?_
  · filter_upwards [hl] with z he'
    have ha := angle_bounds (a := chargeAngle N x t k z) (b := bandAngle x t z) he'
    rw [errorAngle,Real.norm_of_nonneg ha.1]
    exact ha.2.2.2.2
  rw [integral_add' (hi.const_mul 2) (hj.const_mul 2),integral_const_mul,integral_const_mul,he]
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos hD),div_le_iff₀
    (sq_pos_of_pos hD)] at hf
  have hx : (x*N^2)^2 ≤ (1+|x|+|t|)^2*N^6 := by
    rw [mul_pow, ← sq_abs x, ← pow_mul]
    have hx' : |x| ≤ 1+|x|+|t| := by linarith [abs_nonneg t]
    gcongr
    norm_num
  have ht' : (t*N^3)^2 ≤ (1+|x|+|t|)^2*N^6 := by
    rw [mul_pow, ← sq_abs t, ← pow_mul]
    have ht₀ : |t| ≤ 1+|x|+|t| := by linarith [abs_nonneg x]
    gcongr
  linarith only [hg,(le_abs_self _).trans hf,
    mul_le_mul_of_nonneg_right hx (sq_nonneg (Dk k)),
    mul_le_mul_of_nonneg_right ht' (sq_nonneg (Dk k))]

def vectorConstant (C x t : ℝ) := (6+4*C)*(1+|x|+|t|)^2

lemma vectorConstant_ge (hC : 0 < C) (x t : ℝ) : 1 ≤ vectorConstant C x t :=
  one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ (by linarith [abs_nonneg x,abs_nonneg t]))

lemma discrepancy_uniform (h : PhaseMoments q C N ε x t k μ)
    (hl : ∀ᵐ z ∂μ, 0 ≤ z.2.2.2) (hC : 0 < C)
    (hN : 0 < N) (hε : 0 < ε) (hlog : 1 ≤ log (2*N)) :
    |∫ z, errorAngle N x t k z ∂μ| ≤
      vectorConstant C x t*N^4*ε*log (2*N)^7*Dk k^2 + vectorConstant C x t/N^27 := by
  have hT : 1 ≤ 1+|x|+|t| := by linarith [abs_nonneg x,abs_nonneg t]
  have he : 2*C*(1+|x|+|t|) ≤ vectorConstant C x t :=
    mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)
  have hl' : 0 ≤ log (2*N) := zero_le_one.trans hlog
  exact (discrepancy_mean hl h hC hN hε hlog).trans (by gcongr)

end Kpz.Profile.Gauge
