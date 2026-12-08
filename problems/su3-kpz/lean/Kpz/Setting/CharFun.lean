import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

open MeasureTheory Filter
namespace Kpz.Setting

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

lemma integrable_cos (t : ℝ) : Integrable (fun ω : ℝ => Real.cos (ω * t)) μ :=
  Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

lemma integral_cos_eq_re_charFun (t : ℝ) : ∫ ω, Real.cos (ω * t) ∂μ = (charFun μ t).re := by
  rw [charFun_apply_real]
  have hint : Integrable (fun ω : ℝ => Complex.exp (t * ω * Complex.I)) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (Eventually.of_forall fun ω => by rw [Complex.norm_exp]; simp)
  have := Complex.reCLM.integral_comp_comm hint
  rw [show ∀ z : ℂ, z.re = Complex.reCLM z from fun z => rfl, ← this]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  show Real.cos (ω * t) = (Complex.exp (↑t * ↑ω * Complex.I)).re
  rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re, mul_comm]

end Kpz.Setting
