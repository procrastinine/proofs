module

public import Quench.Rapidities.Counting
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Normalization of the critical rapidity density
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

theorem density_pos (x : ℝ) : 0 < density x :=
  one_div_pos.mpr (mul_pos zero_lt_two (cosh_pos _))

theorem density_le (x : ℝ) : density x ≤ 1/2 :=
  one_div_le_one_div_of_le zero_lt_two (by linarith [one_le_cosh (π*x)])

@[simp] theorem density_neg (x : ℝ) : density (-x) = density x := by
  rw [density,density,mul_neg,cosh_neg]

theorem density_deriv (x : ℝ) : HasDerivAt density (-π*tanh (π*x)*density x) x := by
  have hh := ((hasDerivAt_cosh (π*x)).comp x ((hasDerivAt_id' x).const_mul π)).const_mul 2
  have hp := cosh_pos (π*x)
  have hd := hh.inv (by simpa only [Function.comp_apply] using
    (show 2*cosh (π*x) ≠ 0 by positivity))
  unfold density
  simp only [one_div]
  convert hd using 1
  · rfl
  rw [tanh_eq_sinh_div_cosh]
  dsimp only [Function.comp_apply]
  field_simp

@[fun_prop] theorem density_continuous : Continuous density :=
  continuous_iff_continuousAt.mpr fun x => (density_deriv x).continuousAt

theorem cumulative_deriv (x : ℝ) : HasDerivAt cumulative (density x) x := by
  have hh := (hasDerivAt_arctan (exp (-π*x))).comp x
    ((hasDerivAt_id' x).const_mul (-π)).exp
  have hd := (hh.div_const π).const_sub (1/4)
  convert hd using 1
  · rfl
  rw [density,cosh_eq,neg_mul,exp_neg]
  field_simp

@[fun_prop] theorem cumulative_continuous : Continuous cumulative :=
  continuous_iff_continuousAt.mpr fun x => (cumulative_deriv x).continuousAt

theorem cumulative_neg (x : ℝ) : cumulative (-x) = -cumulative x := by
  rw [cumulative,cumulative,mul_neg,exp_neg,arctan_inv_of_pos (exp_pos _)]
  field_simp
  ring

theorem cumulative_top : Tendsto cumulative atTop (𝓝 (1/4)) := by
  have h : Tendsto (fun x : ℝ => -π*x) atTop atBot := by
    simpa only [Function.comp_def,neg_mul,id_eq] using tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop pi_pos)
  have ht := (((continuous_arctan.tendsto 0).comp
    (tendsto_exp_atBot.comp h)).div_const π).const_sub (1/4)
  unfold cumulative
  simpa only [Function.comp_apply,arctan_zero,zero_div,sub_zero] using ht

theorem cumulative_bot : Tendsto cumulative atBot (𝓝 (-(1/4))) := by
  have h := cumulative_top.comp tendsto_neg_atBot_atTop
  simpa only [Function.comp_def,cumulative_neg,neg_neg] using h.neg

theorem even_integrable {f : ℝ → ℝ} (hf : Function.Even f)
    (hi : IntegrableOn f (Ioi 0)) : Integrable f := by
  have hr : IntegrableOn f (Ici (-0)) := by
    rwa [neg_zero,integrableOn_Ici_iff_integrableOn_Ioi]
  have hl : IntegrableOn f (Iic 0) := by simpa only [hf _] using hr.comp_neg_Iic
  simpa only [Iic_union_Ioi,integrableOn_univ] using hl.union hi

theorem density_integrable : Integrable density :=
  even_integrable density_neg (integrableOn_Ioi_deriv_of_nonneg'
    (fun x _ => cumulative_deriv x) (fun x _ => (density_pos x).le) cumulative_top)

theorem density_mass : (∫ x, density x) = 1/2 := by
  rw [integral_of_hasDerivAt_of_tendsto cumulative_deriv density_integrable
    cumulative_bot cumulative_top]
  norm_num

theorem density_tail (x : ℝ) : (∫ y in Ioi x, density y) = arctan (exp (-π*x))/π := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => cumulative_deriv t)
    density_integrable.integrableOn cumulative_top,cumulative]
  ring

end Quench.Bethe
end
