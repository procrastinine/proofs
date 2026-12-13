module

public import Quench.Rapidities.SmoothMoment
public import Quench.Bethe.Cauchy

/-!
# Weighted derivative estimates at the isotropic endpoint
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

theorem rational_pos (ha : 0 < a) (x : ℝ) : 0 < rational a x := by
  unfold rational; positivity

theorem rational_deriv (ha : 0 < a) (x : ℝ) :
    HasDerivAt (rational a) (rational a x * (-2*x/(a^2+x^2))) x := by
  have ht := (((hasDerivAt_id' x).pow 2).const_add (a^2)).const_mul π
  simp only [Pi.pow_apply] at ht
  convert (hasDerivAt_const x a).div ht (by positivity) using 1
  · rfl
  simp only [Nat.cast_ofNat,show (2:ℕ) - 1 = 1 by decide,pow_one,rational]
  field_simp
  ring

theorem rational_diff (ha : 0 < a) : Differentiable ℝ (rational a) :=
  fun x => (rational_deriv ha x).differentiableAt

theorem rational_slope (ha : 0 < a) : Integrable (deriv (rational a)) := by
  rw [funext fun x => (rational_deriv ha x).deriv]
  refine (rational_integrable ha).mul_bdd (c := 1/a) (by apply Measurable.aestronglyMeasurable;fun_prop) (.of_forall fun x => ?_)
  rw [norm_eq_abs,abs_div,abs_mul,abs_neg,abs_of_pos (show (0:ℝ) < 2 by norm_num),
    abs_of_pos (show 0 < a^2+x^2 by positivity),div_le_div_iff₀ (by positivity) ha]
  nlinarith [sq_nonneg (a-|x|),sq_abs x]

theorem rational_moment (ha : 0 < a) :
    Integrable (fun x => x * deriv (rational a) x) := by
  have he (x : ℝ) : x * deriv (rational a) x =
      rational a x * (-2*x^2/(a^2+x^2)) := by rw [(rational_deriv ha x).deriv];ring
  simp_rw [he]
  refine (rational_integrable ha).mul_bdd (c := 2) (by apply Measurable.aestronglyMeasurable;fun_prop) (.of_forall fun x => ?_)
  rw [norm_eq_abs,abs_div,abs_mul,abs_neg,abs_of_pos (show (0:ℝ) < 2 by norm_num),
    abs_of_nonneg (sq_nonneg _),abs_of_pos (show 0 < a^2+x^2 by positivity),
    div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg a]

theorem rational_smoothing_moment (ha : 0 < a) :
    Integrable (fun x => x * deriv (smoothing (rational a)) x) :=
  smoothing_moment (rational_integrable ha) (rational_diff ha)
    (rational_slope ha) (rational_moment ha)

end Quench.Bethe
end
