import Kpz.Profile.WaveSmoothSlope
import Kpz.Profile.WaveSmoothCost

/-!
# The endpoint error of the strip kernel in L¹

There are two effects of moving the strip boundary. The overall
normalization changes, and the rapidity is dilated. Both errors
are linear in the change of height after integration, because the
initial profiles and their derivatives have a common fourth moment.
-/

noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet.Strip

variable {x t : ℝ}

lemma density_normalization (j : Fin 2) (ht : 1/2 ≤ t) (ht' : t ≤ 1) (x : ℝ) :
    |density j t x - initial j (x/t)| ≤ π*strip x*(8*(1-t)) := by
  have hp : 0 < t := by linarith
  let r := if j = 0 then 1 else t
  have hr : t ≤ r := by unfold r; split <;> linarith
  have hr' : r ≤ 1 := by unfold r; split <;> linarith
  have hm : 1/4 ≤ t*r := by nlinarith
  have hm' : t*r ≤ 1 := by nlinarith
  have h₀ : 1-t*r ≤ 2*(1-t) := by nlinarith [sq_nonneg (1-t)]
  have h₁ : 0 < t*r := by linarith
  have h₂ : |1/(t*r)-1| ≤ 8*(1-t) := by
    have h : 0 ≤ 1/(t*r)-1 := sub_nonneg.mpr ((le_div_iff₀ h₁).mpr (by linarith))
    rw [abs_of_nonneg h,sub_le_iff_le_add,div_le_iff₀ h₁]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hm)]
  have h₃ : |initial j (x/t)| ≤ π*strip x := by
    refine (initial_abs j _).trans (mul_le_mul_of_nonneg_left ?_ pi_pos.le)
    rw [div_eq_mul_inv]
    exact strip_mul_le _ (by rw [inv_eq_one_div]; exact (le_div_iff₀ hp).mpr (by linarith))
  have he : density j t x - initial j (x/t) = initial j (x/t)*(1/(t*r)-1) := by
    unfold density
    rw [div_div,mul_sub,mul_one,mul_one_div]
  rw [he,abs_mul]
  exact mul_le_mul h₃ h₂ (abs_nonneg _) (mul_pos pi_pos (strip_pos _)).le

lemma density_approximation (j : Fin 2) (ht : 1/2 ≤ t) (ht' : t ≤ 1) (x : ℝ) :
    |density j t x - initial j x| ≤
      ((8*π+4*π^2)*(1-t)) * (|density 0 1 x| * (1+|x|)^4) := by
  have hs := strip_pos x
  have h₁ : 1 ≤ (1+|x|)^4 := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  have h₂ : |x| ≤ (1+|x|)^4 := (le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (le_add_of_nonneg_right (abs_nonneg _)) (by decide : (4:ℕ) ≠ 0))
  have hn : 0 ≤ 1-t := sub_nonneg.mpr ht'
  rw [density_zero,div_one,div_one,abs_of_pos hs]
  calc
    _ ≤ |density j t x - initial j (x/t)| + |initial j (x/t) - initial j x| :=
      abs_sub_le _ _ _
    _ ≤ π*strip x*(8*(1-t)) + (2*π^2*strip x*|x|)*(2*(1-t)) :=
      add_le_add (density_normalization j ht ht' _) (initial_dilation j ht ht' _)
    _ = 8*π*strip x*(1-t)*1 + 4*π^2*strip x*(1-t)*|x| := by ring
    _ ≤ 8*π*strip x*(1-t)*(1+|x|)^4 + 4*π^2*strip x*(1-t)*(1+|x|)^4 :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left h₂ (by positivity))
    _ = _ := by ring

theorem density_distance :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1/2 ≤ t → t ≤ 1 → ∀ j : Fin 2,
      Integrable (fun x => density j t x - initial j x) ∧
      (∫ x, |density j t x - initial j x|) ≤ C*(1-t) := by
  obtain ⟨C,hC,h⟩ := density_cost
  obtain ⟨hi,hb⟩ := h 1 (by norm_num) le_rfl 0
  refine ⟨(8*π+4*π^2)*C,by positivity,?_⟩
  intro t ht ht' j
  have hm := (density_cont j t).aestronglyMeasurable.sub (initial_integrable j).aestronglyMeasurable
  have h₀ := density_approximation j ht ht'
  have hi' := hi.const_mul ((8*π+4*π^2)*(1-t))
  have hf : Integrable (fun x => density j t x - initial j x) :=
    hi'.mono' hm (.of_forall fun x => (Real.norm_eq_abs _).le.trans (h₀ x))
  refine ⟨hf,(integral_mono hf.abs hi' h₀).trans ?_⟩
  rw [integral_const_mul]
  have hn := sub_nonneg.mpr ht'
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)

end Kpz.Profile.Cut.Jet.Strip
