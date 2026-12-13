import Kpz.Profile.ScatterCdfFourier

/-!
# A common Fourier integrability condition for the two densities

Dilation changes absolute integrability of the temporal response
into a square-root weight on the spatial response. This weight is
exactly what is needed for a global Hölder estimate with exponent
one half.
-/

noncomputable section
open Real MeasureTheory Filter Set
namespace Kpz.Profile.Cosine
open Kpz.Transport

variable {G F : ℝ → ℝ}

lemma weighted_iff (G : ℝ → ℝ) :
    IntegrableOn (fun t => √t*response G t) (Ioi 0) ↔
      IntegrableOn (frequencyResponse G) (Ioi 0) := by
  rw [←integrableOn_Ioi_comp_rpow_iff' (frequencyResponse G) (by norm_num : (3/2:ℝ) ≠ 0)]
  refine integrableOn_congr_fun ?_ measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  simp only [smul_eq_mul]
  rw [show (3/2:ℝ)-1 = 1/2 by norm_num,←Real.sqrt_eq_rpow]
  rw [frequencyResponse,abs_of_pos (by positivity : 0 < t^(3/2:ℝ)),
    ←Real.rpow_mul ht'.le,show (3/2:ℝ)*(2/3)=1 by norm_num,Real.rpow_one]

lemma integrable_of_weighted (hc : Continuous F)
    (hi : IntegrableOn (fun t => √t*F t) (Ioi 0)) : IntegrableOn F (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine (hc.intervalIntegrable 0 1).1.union ?_
  refine (hi.mono_set (Ioi_subset_Ioi zero_le_one)).norm.mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs : 1 ≤ √t := Real.one_le_sqrt.mpr (le_of_lt ht)
  exact le_mul_of_one_le_left (abs_nonneg _) hs

def halfBound (F : ℝ → ℝ) := 2*(∫ t in Ioi (0:ℝ), |√t*F t|)/π

lemma halfBound_nonneg (F : ℝ → ℝ) : 0 ≤ halfBound F := by
  unfold halfBound
  positivity

private lemma cosine_half {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    |cos (t*x)-cos (t*y)| ≤ 2*√t*√|x-y| := by
  have h₁ : |cos (t*x)-cos (t*y)| ≤ 2 := (abs_sub _ _).trans
    (by linarith [abs_cos_le_one (t*x),abs_cos_le_one (t*y)])
  have h₂ := abs_cos_sub_cos_le (t*x) (t*y)
  rw [←mul_sub,abs_mul,abs_of_pos ht] at h₂
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt (abs_nonneg _),sq]
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) (by norm_num)).trans
    (by nlinarith [mul_nonneg ht.le (abs_nonneg (x-y))])

theorem density_half (hF : IntegrableOn F (Ioi 0))
    (hi : IntegrableOn (fun t => √t*F t) (Ioi 0)) (x y : ℝ) :
    |density F x-density F y| ≤ halfBound F*√|x-y| := by
  have hm (z : ℝ) : IntegrableOn (fun t => F t*cos (t*z)) (Ioi 0) := by
    refine hF.norm.mono' (hF.aestronglyMeasurable.mul (by fun_prop)) ?_
    exact ae_of_all _ fun t => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs];exact abs_cos_le_one _)
  rw [density,density,←sub_div,abs_div,abs_of_pos Real.pi_pos,←integral_sub (hm x) (hm y),
    halfBound,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  rw [← integral_const_mul,←integral_mul_const,←Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hi.abs.const_mul 2).mul_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs,←mul_sub,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (cosine_half ht x y) (abs_nonneg _)).trans_eq (by ring)

lemma weighted_decay (hc : Continuous F) {C : ℝ}
    (he : ∀ p : ℝ, 1 ≤ p → |F p| ≤ C*p^(-7/4:ℝ)) :
    IntegrableOn (fun t => √t*F t) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine ((continuous_sqrt.mul hc).intervalIntegrable 0 1).1.union ?_
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-5/4:ℝ) < -1)
    zero_lt_one).const_mul C).mono' (continuous_sqrt.mul hc).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := zero_lt_one.trans ht
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow]
  refine (mul_le_mul_of_nonneg_left (he t (le_of_lt ht)) (by positivity : 0 ≤ t^(1/2:ℝ))).trans_eq ?_
  rw [mul_left_comm,←Real.rpow_add ht',show (1/2:ℝ)+ -7/4 = -5/4 by norm_num]

end Kpz.Profile.Cosine
