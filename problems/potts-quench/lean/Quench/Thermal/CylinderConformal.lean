module

public import Quench.Thermal.TransferSeries

/-!
# Primary covariance on a cylinder

For scalar dimension x the plane kernel pulls back by a conformal
chart through one derivative at each endpoint. Postcomposition by a
Möbius transformation leaves the result unchanged. The exponential
chart gives the hyperbolic and trigonometric cylinder formula.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Thermal

open Complex
open scoped Real

def primary (x : ℝ) (F : ℂ → ℂ) (u v : ℂ) :=
  (‖deriv F u‖ * ‖deriv F v‖ / ‖F u - F v‖^2) ^ x

def mobius (a b c d z : ℂ) := (a*z+b)/(c*z+d)

variable {a b c d u v : ℂ} {F : ℂ → ℂ}

theorem mobius_difference (hu : c*u+d ≠ 0) (hv : c*v+d ≠ 0) :
    mobius a b c d u - mobius a b c d v =
      (a*d-b*c)*(u-v)/((c*u+d)*(c*v+d)) := by
  unfold mobius
  rw [eq_div_iff (mul_ne_zero hu hv),sub_mul,← mul_assoc,div_mul_cancel₀ _ hu,
    mul_comm (c*u+d) (c*v+d),← mul_assoc _ (c*v+d),div_mul_cancel₀ _ hv]
  ring

theorem mobius_comp_deriv (a b : ℂ) (h : DifferentiableAt ℂ F u)
    (hu : c*F u+d ≠ 0) :
    deriv (mobius a b c d ∘ F) u = (a*d-b*c)*deriv F u/(c*F u+d)^2 := by
  have hd := ((h.hasDerivAt.const_mul a).add_const b).div
    ((h.hasDerivAt.const_mul c).add_const d) hu
  exact hd.deriv.trans (by ring)

theorem primary_mobius (x : ℝ) (hf : DifferentiableAt ℂ F u) (hg : DifferentiableAt ℂ F v)
    (he : F u ≠ F v) (h : a*d-b*c ≠ 0) (hu : c*F u+d ≠ 0) (hv : c*F v+d ≠ 0) :
    primary x (mobius a b c d ∘ F) u v = primary x F u v := by
  rw [primary,primary,mobius_comp_deriv a b hf hu,mobius_comp_deriv a b hg hv,
    Function.comp_apply,Function.comp_apply,mobius_difference hu hv]
  simp only [norm_div,norm_mul,norm_pow]
  congr 1
  have hd := norm_ne_zero_iff.mpr h
  have hu' := norm_ne_zero_iff.mpr hu
  have hv' := norm_ne_zero_iff.mpr hv
  have he' := norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)
  field_simp

def destination (u : ℂ) (r θ : ℝ) := u+(-(r:ℂ)+θ*I)

theorem destination_exp (u : ℂ) (r θ : ℝ) : exp (destination u r θ) = exp u * circlePoint r θ :=
  exp_add _ _

theorem exp_distinct (u : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    exp u ≠ exp (destination u r θ) := by
  rw [destination_exp]
  intro h
  have he := (mul_left_cancel₀ (exp_ne_zero u) ((mul_one _).trans h))
  have hp := circlePoint_norm hr θ
  rw [← he,norm_one] at hp
  exact hp.false

theorem primary_exp (x : ℝ) (u : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    primary x exp u (destination u r θ) = cylinder x r θ := by
  have hc : ‖circlePoint r θ‖ = Real.exp (-r) := by
    simp [circlePoint,norm_exp]
  rw [primary,(Complex.hasDerivAt_exp _).deriv,(Complex.hasDerivAt_exp _).deriv,
    destination_exp,← mul_one_sub,norm_mul,norm_mul,mul_pow,circlePoint_square,hc,
    cylinder,Real.rpow_neg (cylinder_gap hr θ).le,← Real.inv_rpow (cylinder_gap hr θ).le]
  congr 1
  have hz := norm_ne_zero_iff.mpr (exp_ne_zero u)
  have hp := Real.exp_pos (-r)
  have hq := cylinder_gap hr θ
  field_simp

theorem cylinder_mobius (x : ℝ) (u : ℂ) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (h : a*d-b*c ≠ 0) (hu : c*exp u+d ≠ 0)
    (hv : c*exp (destination u r θ)+d ≠ 0) :
    primary x (mobius a b c d ∘ exp) u (destination u r θ) = cylinder x r θ :=
  (primary_mobius x (by fun_prop) (by fun_prop) (exp_distinct u hr θ) h hu hv).trans
    (primary_exp x u hr θ)

end Quench.Thermal
