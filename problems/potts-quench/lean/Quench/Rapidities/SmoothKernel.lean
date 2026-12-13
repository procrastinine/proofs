module

public import Quench.Rapidities.Smoothing
public import Quench.Rapidities.Kernel
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Smoothing an integrable kernel by the critical density
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

variable {P Q : ℝ → ℝ}

theorem density_slope_norm (x : ℝ) : ‖deriv density x‖ ≤ π/2 := by
  rw [density_slope,div_eq_mul_one_div π]
  exact norm_product (norm_product_one (by rw [norm_neg,norm_of_nonneg pi_pos.le])
    (tau_bound x)) (density_norm _)

@[fun_prop] theorem density_slope_continuous : Continuous (deriv density) := by
  rw [funext density_slope]
  fun_prop

theorem convolution_integrable (hp : Integrable P) (hq : Integrable Q) :
    Integrable (fun w : ℝ × ℝ => P (w.1 - w.2) * Q w.2) (volume.prod volume) :=
  (measurePreserving_sub_prod volume volume).integrable_comp_of_integrable (hp.mul_prod hq)

theorem smoothing_integrable (hp : Integrable P) : Integrable (smoothing P) :=
  (convolution_integrable density_integrable hp).integral_prod_left

theorem smoothing_mass (hp : Integrable P) : (∫ x, smoothing P x) = (∫ y, P y) / 2 := by
  have hi := convolution_integrable density_integrable hp
  unfold smoothing
  rw [← integral_prod _ hi,integral_prod_symm _ hi]
  simp only [integral_mul_const,integral_sub_right_eq_self,density_mass,integral_const_mul]
  ring

theorem smoothing_even (he : Function.Even P) : Function.Even (smoothing P) := by
  intro x
  unfold smoothing
  rw [← integral_neg_eq_self (fun y => density (-x - y)*P y) volume]
  simp only [he _,neg_sub_neg,← neg_sub x,density_neg]

theorem smoothing_nonneg (hp : ∀ y, 0 ≤ P y) (x : ℝ) : 0 ≤ smoothing P x :=
  integral_nonneg fun _ => mul_nonneg (density_pos _).le (hp _)

theorem smoothing_row (hp : Integrable P) (x : ℝ) :
    Integrable (fun y => density (x-y) * P y) :=
  hp.bdd_mul (density_continuous.measurable.comp
    (measurable_const.sub measurable_id)).aestronglyMeasurable (.of_forall fun _ => density_norm _)

theorem smoothing_deriv (hp : Integrable P) (x : ℝ) :
    HasDerivAt (smoothing P) (∫ y, deriv density (x-y) * P y) x := by
  let F (s y : ℝ) := density (s-y) * P y
  let F' (s y : ℝ) := deriv density (s-y) * P y
  have hm : AEStronglyMeasurable (F' x) volume :=
    (((density_slope_continuous.measurable.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable).mul hp.aestronglyMeasurable)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (s := Set.univ) (x₀ := x) (bound := fun y => π/2 * ‖P y‖)
    univ_mem (.of_forall fun s => (smoothing_row hp s).aestronglyMeasurable)
    (smoothing_row hp x) hm (.of_forall fun y s _ => norm_product
      (density_slope_norm _) le_rfl) (hp.norm.const_mul _) ?_).2
  exact .of_forall fun y s _ => (((density_deriv (s-y)).differentiableAt.hasDerivAt).comp_sub_const
    s y).mul_const (P y)

theorem smoothing_diff (hp : Integrable P) : Differentiable ℝ (smoothing P) :=
  fun x => (smoothing_deriv hp x).differentiableAt

theorem smoothing_deriv_integrable (hp : Integrable P) : Integrable (deriv (smoothing P)) := by
  rw [funext fun x => (smoothing_deriv hp x).deriv]
  exact (convolution_integrable density_slope_integrable hp).integral_prod_left

end Quench.Bethe
end
