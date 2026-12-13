import Kpz.Profile.ScatterOpticalTranslate

/-!
# Approximation of compact tests by triangular averages

The triangular average at scale r has mass r². Multiplying by the
moment kernel contributes another factor r² on a bounded interval,
up to a controlled fourth-order correction. Outside a fixed larger
interval both the test and its approximation vanish.
-/
noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.Optical
open Kpz.Transport Kpz.ZeroMomentum

variable {μ : Measure ℝ} {r b R F : ℝ} {f : ℝ → ℝ}

lemma tent_zero {x : ℝ} (h : r ≤ |x|) : tent r x = 0 :=
  max_eq_right (sub_nonpos.mpr h)

lemma tent_volume (r : ℝ) : Integrable (tent r) := by
  have he : (Icc (-r) r).indicator (tent r) = tent r := by
    ext x
    simp only [indicator_apply,mem_Icc,← abs_le]
    split
    · rfl
    exact (tent_zero (by linarith)).symm
  rw [←he,integrable_indicator_iff measurableSet_Icc]
  exact Continuous.integrableOn_Icc (by unfold tent; fun_prop)

lemma tent_mass (hr : 0 ≤ r) : (∫ x, tent r x) = r^2 := by
  have he : tent r = fun x => (Iic r).indicator (fun y => r-y) |x| := by
    ext x
    simp only [tent,indicator_apply,mem_Iic]
    split
    · exact max_eq_left (by linarith)
    exact max_eq_right (by linarith)
  rw [he, integral_comp_abs (f := (Iic r).indicator (fun y => r-y)),
    integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    inter_comm,Ioi_inter_Iic,←intervalIntegral.integral_of_le hr,
    intervalIntegral.integral_sub intervalIntegrable_const ((show Continuous (fun x : ℝ => x) from continuous_id).intervalIntegrable _ _),
    intervalIntegral.integral_const,integral_id,smul_eq_mul]
  ring

def tentAverage (r : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ y, f y * tent r (x-y)

lemma tent_integrand (hf : Integrable f) (hr : 0 ≤ r) (x : ℝ) :
    Integrable (fun y => f y * tent r (x-y)) := by
  refine (hf.abs.mul_const r).mono' (hf.aestronglyMeasurable.mul
    ((tent_measurable r).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (tent_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (tent_le hr _) (abs_nonneg _)

lemma tent_fubini (μ : Measure ℝ) [IsFiniteMeasure μ] (hf : Integrable f) (hr : 0 ≤ r) :
    Integrable (tentAverage r f) μ ∧
    Integrable (fun y => f y * ∫ x, tent r (x-y) ∂μ) ∧
    (∫ x, tentAverage r f x ∂μ) = ∫ y, f y * ∫ x, tent r (x-y) ∂μ := by
  have hi : Integrable (Function.uncurry fun y x => f y * tent r (x-y)) (volume.prod μ) := by
    refine ((hf.abs.mul_const r).comp_fst μ).mono'
      (hf.aestronglyMeasurable.comp_fst.mul ((tent_measurable r).comp
        (measurable_snd.sub measurable_fst)).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry,Real.norm_eq_abs,abs_mul,abs_of_nonneg (tent_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (tent_le hr _) (abs_nonneg _)
  refine ⟨hi.integral_prod_right,?_,?_⟩
  · simpa only [Function.uncurry,integral_const_mul] using hi.integral_prod_left
  · simpa only [tentAverage,integral_const_mul] using (integral_integral_swap hi).symm

lemma tent_error (hf : Integrable f) (hr : 0 ≤ r)
    (hm : ∀ x y, |x-y| ≤ r → |f y-f x| ≤ b) (x : ℝ) :
    |tentAverage r f x - f x*r^2| ≤ b*r^2 := by
  have hi := (integrable_comp_sub_left (tent r) x).mpr (tent_volume _)
  have he := (integral_sub_left_eq_self (tent r) volume x).trans (tent_mass hr)
  rw [tentAverage,← he,←integral_const_mul,←integral_sub (tent_integrand hf hr x)
    (hi.const_mul _),←Real.norm_eq_abs,←integral_const_mul]
  apply norm_integral_le_of_norm_le (hi.const_mul _)
  refine ae_of_all _ fun y => ?_
  rw [Real.norm_eq_abs, ←sub_mul,abs_mul,abs_of_nonneg (tent_nonneg _ _)]
  rcases le_total |x-y| r with h|h
  · exact mul_le_mul_of_nonneg_right (hm x y h) (tent_nonneg _ _)
  rw [tent_zero h]
  simp

lemma tent_vanish (hs : ∀ y, R-1 < |y| → f y = 0) (hr : r ≤ 1)
    {x : ℝ} (hx : R < |x|) : tentAverage r f x = 0 := by
  have he (y : ℝ) : f y * tent r (x-y) = 0 := by
    rcases lt_or_ge (R-1) |y| with h|h
    · rw [hs y h,zero_mul]
    rw [tent_zero (show r ≤ |x-y| by linarith [abs_sub_abs_le_abs_sub x y]),mul_zero]
  simp [tentAverage,he]

lemma kernel_remainder (r x : ℝ) : |kernT r x - r^2| ≤ x^2*r^4 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (kernT_le _ _))]
  by_cases h : |x*r| ≤ 1
  · by_cases hx : x = 0
    · simp [hx,kernT]
    have hh := (le_abs_self _).trans (Real.cos_bound h)
    have h4 : |x*r|^4 = (x*r)^4 := by rw [show 4=2*2 by rfl,pow_mul,sq_abs,pow_mul]
    rw [h4] at hh
    rw [kernT,ite_eq_right hx]
    have hl : r^2 - x^2*r^4 ≤ 2*(1 - Real.cos (x*r))/x^2 := by
      rw [le_div_iff₀ (sq_pos_of_ne_zero hx)]
      linarith [pow_nonneg (sq_nonneg (x*r)) 2]
    linarith
  have hs : 1 ≤ x^2*r^2 := by nlinarith [sq_abs (x*r)]
  linarith [kernT_nonneg r x,mul_le_mul_of_nonneg_right hs (sq_nonneg r)]

lemma pointwise_error (hf : Integrable f) (hs : ∀ y, R-1 < |y| → f y = 0)
    (hF : ∀ x, |f x| ≤ F) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hm : ∀ x y, |x-y| ≤ r → |f y-f x| ≤ b) (x : ℝ) :
    |kernT r x * tentAverage r f x - r^4*f x| ≤
      (Icc (-R) R).indicator (fun _ => r^4*(b+r^2*R^2*F)) x := by
  simp only [indicator_apply,mem_Icc,←abs_le]
  split
  next hx =>
    have he : kernT r x * tentAverage r f x - r^4*f x =
        kernT r x * (tentAverage r f x-f x*r^2) + (kernT r x-r^2)*f x*r^2 := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (kernT_nonneg _ _),abs_mul,abs_mul,
      abs_of_nonneg (sq_nonneg r)]
    have hx' : x^2 ≤ R^2 := by nlinarith [sq_abs x,abs_nonneg x]
    exact (add_le_add (mul_le_mul (kernT_le _ _) (tent_error hf hr hm _)
      (abs_nonneg _) (sq_nonneg r))
      (mul_le_mul_of_nonneg_right (mul_le_mul ((kernel_remainder r x).trans
        (mul_le_mul_of_nonneg_right hx' (by positivity))) (hF x)
        (abs_nonneg _) (by positivity)) (sq_nonneg r))).trans_eq (by ring)
  next hx =>
    rw [tent_vanish hs hr' (lt_of_not_ge hx),hs x (by linarith)]
    simp

end Kpz.Profile.Optical
