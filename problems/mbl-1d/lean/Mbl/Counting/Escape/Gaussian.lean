module

public import Mbl.Counting.Escape.Angle
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Detecting charge in a fixed interval

Averaging the real part of a characteristic function over the standard
Gaussian measures the expectation of exp(−x²/2). This function is
strictly positive on every bounded interval. Its integral detects any
positive probability of finite transfer, however small.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting.Escape

open MeasureTheory Filter
open scoped Topology ENNReal

open ProbabilityTheory

/-- Integrate the real part against the standard Gaussian. -/
def gaussianTest (μ : Measure ℝ) :=
  ∫ a, (charFun μ a).re ∂gaussianReal 0 1

theorem re_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    (charFun μ a).re = ∫ x, Real.cos (a*x) ∂μ := by
  have hi : Integrable (fun x : ℝ => Complex.exp (↑(a*x) * Complex.I)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ (fun x => ?_))
    exact (Complex.norm_exp_ofReal_mul_I _).le
  rw [charFun_apply_real]
  simp_rw [← Complex.ofReal_mul]
  simpa only [RCLike.re_to_complex,Complex.exp_ofReal_mul_I_re] using (integral_re hi).symm

/-- The Gaussian identity holds for an arbitrary probability measure
on the line, with no assumptions on its density or moments. -/
theorem gaussian_identity (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    gaussianTest μ = ∫ x, Real.exp (-(x^2)/2) ∂μ := by
  have hi : Integrable (Function.uncurry (fun a x : ℝ => Real.cos (a*x)))
      ((gaussianReal 0 1).prod μ) := by
    refine Integrable.of_bound (by unfold Function.uncurry; fun_prop) 1
      (ae_of_all _ fun p => ?_)
    exact (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one _)
  unfold gaussianTest
  simp_rw [re_charFun]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp_rw [mul_comm _ x,← re_charFun,charFun_gaussianReal]
  rw [← Complex.ofReal_re (Real.exp _),Complex.ofReal_exp]
  simp [neg_div]

theorem gaussian_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun x : ℝ => Real.exp (-(x^2)/2)) μ := by
  refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])

theorem range_le_gaussian (μ : Measure ℝ) [IsProbabilityMeasure μ] (R : ℝ) :
    Real.exp (-(R^2)/2) * μ.real {x | |x| ≤ R} ≤ gaussianTest μ := by
  rw [gaussian_identity,mul_comm,← smul_eq_mul,← setIntegral_const]
  have hi := gaussian_integrable μ
  refine le_trans (setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn
    (measurableSet_le continuous_abs.measurable measurable_const) ?_)
    (setIntegral_le_integral hi (ae_of_all _ fun x => (Real.exp_pos _).le))
  intro x hx
  apply Real.exp_le_exp.mpr
  have h : x^2 ≤ R^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) (show |x| ≤ R from hx) 2
  linarith

end Mbl.Counting.Escape
