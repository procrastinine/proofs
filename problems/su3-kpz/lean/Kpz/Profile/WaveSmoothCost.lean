import Kpz.Profile.WaveSmoothKernel

/-!
# A common fourth moment for the paired strip densities

The strip density and the density for its horizontal derivative
both decay exponentially, uniformly over heights in the upper
half of the parameter interval.
-/

noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet.Strip

variable {x t : ℝ}

lemma polynomial_fourth (x : ℝ) : (1+|x|)^4 ≤ 4^4 * exp |x| := by
  have h : 1+|x| ≤ 4*exp (|x|/4) := by linarith [add_one_le_exp (|x|/4)]
  refine (pow_le_pow_left₀ (by positivity) h 4).trans_eq ?_
  rw [mul_pow,← exp_nat_mul]
  norm_num
  ring

theorem density_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1/2 ≤ t → t ≤ 1 → ∀ j : Fin 2,
      Integrable (fun x => |density j t x| * (1+|x|)^4) ∧
      (∫ x, |density j t x| * (1+|x|)^4) ≤ C := by
  have he := Smear.envelope_pos
  refine ⟨4^4 * Smear.envelope * π,by positivity,?_⟩
  intro t ht ht' j
  obtain ⟨hi,h⟩ := cauchy_kernel (show (0:ℝ)<1 by norm_num)
  let f := fun x => |density j t x| * (1+|x|)^4
  have hle (x : ℝ) : f x ≤ 4^4 * Smear.envelope * (1/(1+|x|)^2) := by
    calc
      _ ≤ |density j t x| * (4^4 * exp |x|) :=
        mul_le_mul_of_nonneg_left (polynomial_fourth _) (abs_nonneg _)
      _ = 4^4 * (|density j t x| * exp |x|) := by ring
      _ ≤ _ := by
        rw [mul_assoc (4^4)]
        exact mul_le_mul_of_nonneg_left (Smear.density_weight j ht ht' x) (by positivity)
  have hm : Measurable f :=
    (density_cont j t).measurable.abs.mul ((measurable_const.add measurable_id.abs).pow_const _)
  have hi' := hi.const_mul (4^4 * Smear.envelope)
  have hf : Integrable f := by
    refine hi'.mono' hm.aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f x by unfold f; positivity)]
    exact hle x
  refine ⟨hf,(integral_mono hf hi' hle).trans ?_⟩
  rw [integral_const_mul]
  simpa only [div_one] using (mul_le_mul_of_nonneg_left h
    (show 0 ≤ 4^4 * Smear.envelope by positivity))

end Kpz.Profile.Cut.Jet.Strip
