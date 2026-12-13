module

public import Quench.Rapidities.SmoothKernel
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# First absolute moment of the smoothed derivative
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

theorem density_exp (x : ℝ) : density x ≤ exp (-π*x) := by
  rw [density,cosh_eq,neg_mul,exp_neg,← one_div]
  exact one_div_le_one_div_of_le (exp_pos _) (by linarith [show 0 < 1 / exp (π*x) by positivity])

theorem density_moment : Integrable (fun x => x * density x) := by
  have hm : Continuous (fun x => x * density x) := by fun_prop
  rw [← integrable_norm_iff hm.aestronglyMeasurable]
  refine even_integrable (fun x => by rw [density_neg,neg_mul,norm_neg]) ?_
  have hi := (integrableOn_exp_mul_Ioi (show -π/2 < 0 by linarith [pi_pos]) 0).const_mul (2/π)
  refine hi.mono' hm.norm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 ≤ x := (mem_Ioi.mp hx).le
  have hu : x ≤ (2/π)*exp (π*x/2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ pi_pos]
    linarith [add_one_le_exp (π*x/2)]
  rw [norm_norm,norm_of_nonneg (mul_nonneg hx' (density_pos x).le)]
  refine (mul_le_mul hu (density_exp x) (density_pos x).le (by positivity)).trans_eq ?_
  rw [mul_assoc,← exp_add]
  congr 2
  ring

variable {P : ℝ → ℝ}

theorem smoothing_slope (hp : Integrable P) (hd : Differentiable ℝ P)
    (hi : Integrable (deriv P)) (x : ℝ) :
    deriv (smoothing P) x = ∫ y, density (x-y) * deriv P y := by
  have h₁ : Integrable (fun y => -deriv density (x-y) * P y) := by
    refine hp.bdd_mul (c := π/2) ?_ (.of_forall fun y => ?_)
    · exact ((density_slope_continuous.measurable.comp (measurable_const.sub
        measurable_id)).neg).aestronglyMeasurable
    · rw [norm_neg];exact density_slope_norm _
  have h₂ := smoothing_row hi x
  have h₃ (y : ℝ) : HasDerivAt (fun t => density (x-t) * P t)
      (-deriv density (x-y) * P y + density (x-y) * deriv P y) y :=
    ((density_deriv (x-y)).differentiableAt.hasDerivAt.comp_const_sub x y).fun_mul
      (hd y).hasDerivAt
  have he := integral_eq_zero_of_hasDerivAt_of_integrable h₃ (h₁.add h₂) (smoothing_row hp x)
  rw [integral_add h₁ h₂] at he
  simp only [neg_mul,integral_neg] at he
  rw [(smoothing_deriv hp x).deriv]
  linarith

/-- The first moment of `P` itself may diverge. Moving the derivative
to `P` avoids requiring that moment at the isotropic point. -/
theorem smoothing_moment (hp : Integrable P) (hd : Differentiable ℝ P)
    (hi : Integrable (deriv P)) (hm : Integrable (fun x => x * deriv P x)) :
    Integrable (fun x => x * deriv (smoothing P) x) := by
  have h₁ := convolution_integrable density_moment hi
  have h₂ := convolution_integrable density_integrable hm
  have h₃ : Integrable (fun w : ℝ × ℝ => w.1 * (density (w.1-w.2) * deriv P w.2))
      (volume.prod volume) := by
    refine (h₁.add h₂).congr (.of_forall fun w => ?_)
    simp only [Pi.add_apply]
    ring
  simp_rw [smoothing_slope hp hd hi,← integral_const_mul]
  exact h₃.integral_prod_left

end Quench.Bethe
end
