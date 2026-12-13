import Kpz.Profile.WaveFrequencyTest
import Kpz.Profile.ScatterOpticalNormalizer

/-!
# Power integrals for the square-root transform

The transform grows quadratically at the origin and linearly at
infinity. Its Mellin integral is therefore finite for orders strictly
between one and two. The same estimates give an elementary upper
bound on the optical normalization at order four thirds.
-/

noncomputable section
open Real Set MeasureTheory
namespace Kpz.Profile.Optical
open Kpz.Transport

variable {p q : ℝ}

def powerKernel (p q t : ℝ) := t^q * weight p t

lemma powerKernel_eq {t : ℝ} (ht : 0 < t) (p q : ℝ) :
    powerKernel p q t = t^(q-p-1) := by
  rw [powerKernel,weight,abs_of_pos ht,← Real.rpow_add ht]
  congr 1
  ring

lemma power_near (h : p < q) :
    IntegrableOn (powerKernel p q) (Ioc 0 1) ∧
    (∫ t in Ioc (0:ℝ) 1, powerKernel p q t) = 1/(q-p) := by
  have he : powerKernel p q =ᵐ[volume.restrict (Ioc 0 1)] (fun t => t^(q-p-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using powerKernel_eq ht.1 _ _
  have hh : -1 < q-p-1 := by linarith
  constructor
  · exact (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hh).1.congr he.symm
  rw [integral_congr_ae he,← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl hh),sub_add_cancel,Real.one_rpow,Real.zero_rpow (sub_pos.mpr h).ne',sub_zero]

lemma power_far (h : q < p) :
    IntegrableOn (powerKernel p q) (Ioi 1) ∧
    (∫ t in Ioi (1:ℝ), powerKernel p q t) = 1/(p-q) := by
  have he : powerKernel p q =ᵐ[volume.restrict (Ioi 1)] (fun t => t^(q-p-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact powerKernel_eq (zero_lt_one.trans ht) _ _
  have hh : q-p-1 < -1 := by linarith
  constructor
  · exact (integrableOn_Ioi_rpow_of_lt hh zero_lt_one).congr he.symm
  rw [integral_congr_ae he,integral_Ioi_rpow_of_lt hh zero_lt_one,sub_add_cancel,
    Real.one_rpow,← neg_div_neg_eq]
  ring

def rootKernel (p t : ℝ) := (√(1+t^2)-1)*weight p t

def rootNormalizer (p : ℝ) := ∫ t in Ioi (0:ℝ), rootKernel p t

def rootUpper (p : ℝ) := 1/(2*(2-p))+1/(p-1)-1/p+1/(2*(p+1))

lemma rootKernel_nonneg (p t : ℝ) : 0 ≤ rootKernel p t := by
  refine mul_nonneg (sub_nonneg.mpr ?_) (weight_nonneg _ _)
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  simpa using sq_nonneg t

private lemma rootKernel_le (p t : ℝ) :
    rootKernel p t ≤ (1/2)*powerKernel p 2 t := by
  rw [rootKernel,powerKernel,Real.rpow_two,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (weight_nonneg _ _)
  rw [sub_le_iff_le_add,Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith [sq_nonneg (t^2)]⟩

private lemma rootKernel_tail (p : ℝ) {t : ℝ} (ht : 0 < t) :
    rootKernel p t ≤ powerKernel p 1 t - powerKernel p 0 t + (1/2)*powerKernel p (-1) t := by
  simp only [rootKernel,powerKernel,Real.rpow_one,Real.rpow_zero,Real.rpow_neg_one,
    ←mul_assoc,←sub_mul,←add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (weight_nonneg _ _)
  rw [sub_le_iff_le_add,show t-1+1/2*t⁻¹+1=t+1/(2*t) by ring,Real.sqrt_le_iff]
  constructor
  · positivity
  field_simp
  nlinarith

theorem root_upper (hp : 1 < p) (hp' : p < 2) :
    IntegrableOn (rootKernel p) (Ioi 0) ∧ rootNormalizer p ≤ rootUpper p := by
  have hm : Measurable (rootKernel p) := by unfold rootKernel weight; fun_prop
  have ha := power_near hp'
  have hb := power_far hp
  have hc := power_far (show 0 < p by linarith)
  have hd := power_far (show -1 < p by linarith)
  let X := fun t => (1/2)*powerKernel p 2 t
  let Y := fun t => powerKernel p 1 t - powerKernel p 0 t + (1/2)*powerKernel p (-1) t
  have hX : IntegrableOn X (Ioc 0 1) := ha.1.const_mul _
  have hY : IntegrableOn Y (Ioi 1) := (hb.1.sub hc.1).add (hd.1.const_mul _)
  have h₁ : ∀ᵐ t ∂volume.restrict (Ioc 0 1), ‖rootKernel p t‖ ≤ X t :=
    ae_of_all _ fun t => by rw [Real.norm_of_nonneg (rootKernel_nonneg _ _)];exact rootKernel_le p t
  have h₂ : ∀ᵐ t ∂volume.restrict (Ioi 1), ‖rootKernel p t‖ ≤ Y t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (rootKernel_nonneg _ _)]
    exact rootKernel_tail p (zero_lt_one.trans ht)
  have hi : IntegrableOn (rootKernel p) (Ioc 0 1) := hX.mono' hm.aestronglyMeasurable h₁
  have hj : IntegrableOn (rootKernel p) (Ioi 1) := hY.mono' hm.aestronglyMeasurable h₂
  rw [rootNormalizer,← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine ⟨hi.union hj,?_⟩
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi hj]
  refine (add_le_add ((le_abs_self _).trans (norm_integral_le_of_norm_le hX h₁))
    ((le_abs_self _).trans (norm_integral_le_of_norm_le hY h₂))).trans_eq ?_
  unfold X Y rootUpper
  rw [integral_const_mul,ha.2,integral_add (hb.1.fun_sub hc.1) (hd.1.const_mul _),
    integral_sub hb.1 hc.1,integral_const_mul,hb.2,hc.2,hd.2,sub_zero,sub_neg_eq_add,←div_div,←div_div (1:ℝ) 2 (p+1)]
  ring

lemma root_dilate (hp : 1 < p) (hp' : p < 2) (x : ℝ) :
    IntegrableOn (fun t => (√(1+t^2*x^2)-1)*weight p t) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), (√(1+t^2*x^2)-1)*weight p t) = |x|^p*rootNormalizer p := by
  rcases eq_or_ne x 0 with rfl|hx
  · simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
  have h := abs_pos.mpr hx
  have he (t : ℝ) : (√(1+t^2*x^2)-1)*weight p t = |x|^(1+p)*rootKernel p (|x| * t) := by
    simp only [rootKernel,weight,mul_pow,sq_abs,abs_mul,abs_abs,
      Real.mul_rpow (abs_nonneg x) (abs_nonneg t),mul_comm (x^2) (t^2)]
    have ha : |x|^(1+p) * |x|^(-1-p) = 1 := by
      rw [←Real.rpow_add h,show (1+p)+(-1-p)=0 by ring,Real.rpow_zero]
    linear_combination -(√(1+t^2*x^2)-1)*|t|^(-1-p)*ha
  simp_rw [he]
  constructor
  · exact ((integrableOn_Ioi_comp_mul_left_iff (rootKernel p) 0 h).mpr
      (by simpa only [mul_zero] using (root_upper hp hp').1)).const_mul _
  rw [integral_const_mul,integral_comp_mul_left_Ioi _ _ h,mul_zero,smul_eq_mul,
    rootNormalizer,add_comm 1 p,Real.rpow_add_one h.ne']
  field_simp

lemma smoothNormalizer_root : smoothNormalizer = 2*rootNormalizer (4/3) := by
  rw [rootNormalizer,←integral_comp_abs]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  by_cases hx : x = 0
  · simp [hx,rootKernel,Real.zero_rpow (by norm_num : (-1/3:ℝ) ≠ 0)]
  have hp := abs_pos.mpr hx
  change |x|^(-1/3:ℝ)/(1+√(1+x^2)) = rootKernel (4/3) |x|
  rw [rootKernel,weight,abs_abs,sq_abs,div_eq_iff (by positivity),
    show (-1/3:ℝ) = 2 + (-1-4/3) by norm_num,Real.rpow_add hp,Real.rpow_two,sq_abs]
  linear_combination -|x|^(-1-4/3:ℝ)*(Real.sq_sqrt (show 0 ≤ 1+x^2 by positivity))

lemma smoothNormalizer_small : smoothNormalizer ≤ 45/7 := by
  rw [smoothNormalizer_root]
  exact (mul_le_mul_of_nonneg_left (root_upper (by norm_num : (1:ℝ)<4/3)
    (by norm_num)).2 (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num [rootUpper])

end Kpz.Profile.Optical
