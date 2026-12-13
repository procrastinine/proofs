import Kpz.Profile.LimitEnsemble
import Kpz.Profile.ScatterGaugeZone

/-!
# The cost of approximating a vector by a Poisson word

The relative phase compares each list with the physical evolution.
Its conditional expectation is nonnegative, so it controls a vector
error even when two scalar costs happen to agree.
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

def chargeAngle (N x t k : ℝ) (z : PhaseState) :=
  x*(-(N^2)*k) + t*(N^3*z.1)

def bandAngle (x t : ℝ) (z : PhaseState) := x*z.2.1 + t*z.2.2.1

def errorAngle (N x t k : ℝ) (z : PhaseState) :=
  1-exp (-z.2.2.2)*cos (chargeAngle N x t k z-bandAngle x t z)

lemma angle_bounds {a b E : ℝ} (he : 0 ≤ E) :
    let Y := 1-exp (-E)*cos (a-b)
    0 ≤ Y ∧ Y ≤ 2 ∧ 1-cos (a-b) ≤ 2*Y ∧
      Y ≤ |a-b|+E ∧ Y ≤ 2*(1-cos a)+2*(1-exp (-E)*cos b) := by
  intro Y
  have hx := (exp_pos (-E)).le
  have hy := exp_le_one_iff.mpr (neg_nonpos.mpr he)
  have hz : 1-cos (a-b) ≤ 2*(1-cos a)+2*(1-cos b) := by
    rw [Real.cos_sub]
    nlinarith only [Real.sin_sq_add_cos_sq a,Real.sin_sq_add_cos_sq b,
      sq_nonneg (1-cos a),sq_nonneg (1-cos b),sq_nonneg (sin a+sin b),
      mul_nonneg (sub_nonneg.mpr (cos_le_one a)) (sub_nonneg.mpr (cos_le_one b))]
  have h₁ : 1-cos (a-b) ≤ |a-b| := by
    simpa only [Real.cos_zero,zero_sub,abs_neg] using
      (le_abs_self _).trans (Real.abs_cos_sub_cos_le 0 (a-b))
  have h₂ := abs_le.mp (damped_pointwise (a-b) he).2
  unfold Y
  refine ⟨sub_nonneg.mpr ((mul_le_of_le_one_right hx (cos_le_one _)).trans hy),
    (le_abs_self _).trans (damped_pointwise (a-b) he).1,?_,by linarith,?_⟩
  · have hb := abs_le.mp (abs_cos_le_one (a-b))
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hb.2),
      mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ 1+cos (a-b) by linarith only [hb])]
  linarith only [mul_le_mul_of_nonneg_left hz hx,hy,
    mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr (cos_le_one a))]

lemma errorAngle_linear {z : PhaseState} (he : 0 ≤ z.2.2.2) (N x t k : ℝ) :
    errorAngle N x t k z ≤
      (1+|x|+|t|)*(|-(N^2)*k-z.2.1| + |N^3*z.1-z.2.2.1|) + z.2.2.2 := by
  refine (angle_bounds (a := chargeAngle N x t k z) (b := bandAngle x t z) he).2.2.2.1.trans
    (add_le_add ?_ le_rfl)
  rw [chargeAngle,bandAngle,add_sub_add_comm,←mul_sub,←mul_sub,mul_add]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg t]) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg x]) (abs_nonneg _))

variable (hl : ∀ᵐ z ∂μ, 0 ≤ z.2.2.2)
include hl

lemma errorAngle_integrable (N x t k : ℝ) : Integrable (errorAngle N x t k) μ := by
  refine Integrable.of_bound (by unfold errorAngle chargeAngle bandAngle;fun_prop) 2 ?_
  filter_upwards [hl] with z he
  rw [Real.norm_eq_abs]
  exact (damped_pointwise _ he).1

lemma errorAngle_mean (N x t k : ℝ) :
    |∫ z, errorAngle N x t k z ∂μ| ≤ 2 := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const (2:ℝ)) ?_).trans_eq (by simp)
  filter_upwards [hl] with z he
  rw [Real.norm_eq_abs]
  exact (damped_pointwise _ he).1

lemma discrepancy_mean (h : PhaseMoments q C N ε x t k μ) (hC : 0 < C)
    (hN : 0 < N) (hε : 0 < ε) (hlog : 1 ≤ log (2*N)) :
    |∫ z, errorAngle N x t k z ∂μ| ≤
      2*C*(1+|x|+|t|)*N^4*ε*log (2*N)^7*Dk k^2 + 2*C*(1+|x|+|t|)/N^27 := by
  let T := 1+|x|+|t|
  have hT : 0 < T := by unfold T; positivity
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((h.discrepancy.const_mul T).add h.loss) ?_).trans ?_
  · filter_upwards [hl] with z he
    have hp := (angle_bounds (a := chargeAngle N x t k z) (b := bandAngle x t z) he).1
    rw [errorAngle,Real.norm_of_nonneg hp]
    exact errorAngle_linear he _ _ _ _
  simp only [Pi.add_apply]
  rw [integral_add (h.discrepancy.const_mul T) h.loss,integral_const_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left h.discrepancy_le hT.le) h.loss_le).trans ?_
  have hu : C*T*Dk k^2*N^4*ε ≤ C*T*Dk k^2*N^4*ε*log (2*N)^7 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlog)
  have hv : 0 ≤ C*T/N^27 := by positivity
  unfold T at *
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [hu,hv]

end Kpz.Profile.Gauge
