module

public import Quench.Thermal.Density

/-!
# Integral in the thermal cone

The probability profile and the Fourier cosine integral agree at every
momentum and time. The same change of variables computes the mixed
Laplace and cosine integral for all the integer harmonics.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
open scoped ENNReal

namespace Quench.Thermal

variable {x : ℝ}

def sectionMode (x κ u : ℝ) :=
  ∫ r in Ioo (-u) u, cos (κ*r) / (2*(cosh u - cosh r)) ^ x

private theorem wedge_slice (hx : 0 < x) (hx' : x < 1) (F : ℝ × ℝ → ℝ) (u : ℝ) :
    (∫ r, F (r,u) * (wedge x (r,u)).toReal) =
      (∫ r in Ioo (-u) u, F (r,u) / (2*(cosh u-cosh r)) ^ x) / mass x ^ 2 := by
  rw [← integral_div,← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  refine ae_of_all _ fun r => ?_
  by_cases hr : |r| < u
  · have hu : cosh r < cosh u := cosh_lt_cosh.mpr (hr.trans_le (le_abs_self _))
    rw [indicator_of_mem (show r ∈ Ioo (-u) u from abs_lt.mp hr)]
    simp only [wedge,ite_eq_left hr]
    rw [ENNReal.toReal_ofReal (inside_pos hx hx' (q := (r,u)) hr).le,inside,
      rpow_neg (mul_pos zero_lt_two (sub_pos.mpr hu)).le]
    ring
  · rw [indicator_of_notMem (show r ∉ Ioo (-u) u from fun h => hr (abs_lt.mpr h))]
    simp [wedge,hr]

theorem wedge_expectation (hx : 0 < x) (hx' : x < 1) {F : ℝ × ℝ → ℝ}
    (hm : Measurable F)
    (hi : Integrable (F ∘ coordinates) ((law x).prod (law x))) :
    Integrable (fun q => F q * (wedge x q).toReal) ∧
    (∫ p, F (coordinates p) ∂(law x).prod (law x)) =
      2 * ∫ q, F q * (wedge x q).toReal := by
  have hf := (integrable_map_measure hm.aestronglyMeasurable
    coordinates_continuous.measurable.aemeasurable).mpr hi
  rw [coordinates_density hx hx',integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top,
    integrable_withDensity_iff (wedge_measurable _) (ae_of_all _ (wedge_finite _))] at hf
  refine ⟨hf,?_⟩
  rw [← integral_map coordinates_continuous.measurable.aemeasurable hm.aestronglyMeasurable,
    coordinates_density hx hx',integral_smul_measure,ENNReal.toReal_ofReal zero_le_two,
    smul_eq_mul,integral_withDensity_eq_integral_toReal_smul (wedge_measurable _)
      (ae_of_all _ (wedge_finite _))]
  simp only [smul_eq_mul,mul_comm (wedge _ _).toReal]

theorem coordinates_integral (hx : 0 < x) (hx' : x < 1) {F : ℝ × ℝ → ℝ}
    (hm : Measurable F)
    (hi : Integrable (F ∘ coordinates) ((law x).prod (law x))) :
    (∫ p, F (coordinates p) ∂(law x).prod (law x)) =
      2 / mass x ^ 2 * ∫ u, ∫ r in Ioo (-u) u, F (r,u) / (2*(cosh u-cosh r)) ^ x := by
  obtain ⟨hf,he⟩ := wedge_expectation hx hx' hm hi
  erw [he,integral_prod_symm _ hf]
  simp only [wedge_slice hx hx' F,integral_div]
  ring

theorem profile_integral (hx : 0 < x) (hx' : x < 1) (κ T : ℝ) :
    profile x (κ,T) = 2 / mass x ^ 2 * ∫ u in Ioi |T|, sectionMode x κ u := by
  have _ := law_probability hx hx'
  let F := contribution (Prod.snd (α := ℝ) (β := ℝ)) Prod.fst (κ,T)
  have hm : Measurable F :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      ((measurable_const.mul measurable_fst).cos) measurable_const
  have hi : Integrable (F ∘ coordinates) ((law x).prod (law x)) :=
    (integrable_const (1:ℝ)).mono' (hm.comp coordinates_continuous.measurable).aestronglyMeasurable
      (ae_of_all _ fun p => contribution_bound _ _ _ _)
  change (∫ p, F (coordinates p) ∂(law x).prod (law x)) = _
  rw [coordinates_integral hx hx' hm hi,← integral_indicator measurableSet_Ioi]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  by_cases hu : |T| < u
  · simp only [F,contribution,ite_eq_left hu,indicator_of_mem (mem_Ioi.mpr hu),sectionMode]
  · simp [F,contribution,hu,indicator]

theorem value_integral (hx : 0 < x) (hx' : x < 1) (κ : ℝ) (m : ℕ) :
    value x κ m = 2 / mass x ^ 2 * ∫ u in Ioi (0:ℝ), decay m u * sectionMode x κ u := by
  have _ := law_probability hx hx'
  let F (q : ℝ × ℝ) := decay m q.2 * cos (κ*q.1)
  have hm : Measurable F := by unfold F decay;fun_prop
  have hi : Integrable (F ∘ coordinates) ((law x).prod (law x)) := by
    refine (integrable_const (1:ℝ)).mono' (hm.comp coordinates_continuous.measurable).aestronglyMeasurable ?_
    filter_upwards [(pair_delay (law_positive x)).positive] with p hp
    simp only [Function.comp_apply,F,coordinates,norm_mul,Real.norm_of_nonneg (decay_pos _ _).le]
    refine (mul_le_of_le_one_right (decay_pos _ _).le (abs_cos_le_one _)).trans ?_
    rw [decay,exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hp.le
  rw [← transform_value hx hx',← pair_harmonic (law_positive x)]
  change (∫ p, F (coordinates p) ∂(law x).prod (law x)) = _
  rw [coordinates_integral hx hx' hm hi,← integral_indicator measurableSet_Ioi]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun u => ?_
  by_cases hu : 0 < u
  · simp only [F,mul_div_assoc,integral_const_mul,indicator_of_mem (mem_Ioi.mpr hu),sectionMode]
  · simp [indicator,hu]

end Quench.Thermal
end
