module

public import Quench.Rapidities.Density
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The logarithmic derivative as a bounded weight
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

def tau (x : ℝ) := tanh (π*x)

def pulse (x : ℝ) := π/(cosh (π*x))^2

theorem tau_bound (x : ℝ) : ‖tau x‖ ≤ 1 := (Real.abs_tanh_lt_one _).le

theorem tau_deriv (x : ℝ) : HasDerivAt tau (pulse x) x := by
  have h := (hasDerivAt_id' x).const_mul π
  have hp := cosh_pos (π*x)
  have hd := ((hasDerivAt_sinh (π*x)).comp x h).div
    ((hasDerivAt_cosh (π*x)).comp x h) hp.ne'
  unfold tau
  simp only [tanh_eq_sinh_div_cosh]
  convert hd using 1
  · rfl
  unfold pulse
  dsimp only [Function.comp_apply]
  congr 1
  linear_combination -π * cosh_sq_sub_sinh_sq (π*x)

@[fun_prop] theorem tau_continuous : Continuous tau :=
  continuous_iff_continuousAt.mpr fun x => (tau_deriv x).continuousAt

theorem pulse_pos (x : ℝ) : 0 < pulse x := div_pos pi_pos (sq_pos_of_pos (cosh_pos _))

theorem tau_top : Tendsto tau atTop (𝓝 1) := by
  have he := tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop pi_pos)
  have ht := ((he.inv_tendsto_atTop.pow 2).const_sub 1).div
    ((he.inv_tendsto_atTop.pow 2).const_add 1) (by norm_num)
  norm_num at ht
  refine ht.congr fun x => ?_
  simp only [Pi.div_apply,tau,tanh_eq,exp_neg]
  field_simp

theorem tau_bot : Tendsto tau atBot (𝓝 (-1)) := by
  have h := tau_top.comp tendsto_neg_atBot_atTop
  unfold tau
  simpa only [Function.comp_def,tau,mul_neg,tanh_neg,neg_neg] using h.neg

theorem pulse_integrable : Integrable pulse := by
  refine even_integrable (fun x => by rw [pulse,pulse,mul_neg,cosh_neg]) ?_
  exact integrableOn_Ioi_deriv_of_nonneg' (fun x _ => tau_deriv x)
    (fun x _ => (pulse_pos x).le) tau_top

theorem pulse_mass : (∫ x, pulse x) = 2 := by
  rw [integral_of_hasDerivAt_of_tendsto tau_deriv pulse_integrable tau_bot tau_top]
  norm_num

theorem tau_strict : StrictMono tau :=
  strictMono_of_deriv_pos fun x => by rw [(tau_deriv x).deriv];exact pulse_pos x

theorem density_top : Tendsto density atTop (𝓝 0) := by
  have he := tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop pi_pos)
  refine squeeze_zero (fun x => (density_pos x).le) ?_ he.inv_tendsto_atTop
  intro x
  change density x ≤ (exp (π*x))⁻¹
  rw [density,cosh_eq,← one_div]
  exact one_div_le_one_div_of_le (exp_pos _) (by linarith [exp_pos (-(π*x))])

theorem density_bot : Tendsto density atBot (𝓝 0) := by
  simpa only [Function.comp_def,density_neg] using density_top.comp tendsto_neg_atBot_atTop

theorem density_norm (x : ℝ) : ‖density x‖ ≤ 1/2 := by
  rw [norm_of_nonneg (density_pos _).le]
  exact density_le x

theorem density_slope (x : ℝ) : deriv density x = -π*tau x*density x :=
  (density_deriv x).deriv

theorem density_slope_integrable : Integrable (deriv density) := by
  have hi := (density_integrable.bdd_mul tau_continuous.aestronglyMeasurable
    (.of_forall tau_bound)).const_mul (-π)
  exact hi.congr (.of_forall fun x => by rw [density_slope,mul_assoc])

theorem slope_mass : (∫ x, deriv density x) = 0 := by
  simpa only [sub_zero] using integral_of_hasDerivAt_of_tendsto
    (fun x => (density_deriv x).differentiableAt.hasDerivAt) density_slope_integrable density_bot density_top

end Quench.Bethe
end
