module

public import Squeezing.MixedAngles

@[expose] public section

/-!
# Asymptotic determinant of the normalized covariance

The two largest terms cancel. The surviving contribution from the
charge-dependent shear comes from the cubic binomial coefficient.
-/

noncomputable section
namespace Squeezing.Mixed

open Filter OAT CubicTime
open scoped Topology

variable {μ : ℕ → ℝ} {a : ℝ}

theorem leading_identity (n : ℕ) (s : ℝ) :
    leading n (s^2) = fraction 1 n *
      (-((scale n)⁻¹ * (scale n^2*s)^2) +
       2 * fraction 0 n * (scale n)⁻¹^2 * (scale n^2*s)^4 +
       fraction 0 n * fraction (-1) n * fraction (-11) n / 6 * (scale n^2*s)^6) := by
  have hp := scale_positive n
  unfold leading fraction
  field_simp
  ring

theorem Window.leading_limit (h : Window μ a) (ha : 0 < a) :
    Tendsto (fun n => leading n (Real.sin (μ n)^2)) atTop (𝓝 (a^6/6)) := by
  have hs := h.sine ha
  have hl := (inverse_limit.mul (hs.pow 2)).neg
  have hm := (((fraction_limit 0).const_mul 2).mul (inverse_limit.pow 2)).mul (hs.pow 4)
  have hr := ((((fraction_limit 0).mul (fraction_limit (-1))).mul
    (fraction_limit (-11))).div_const 6).mul (hs.pow 6)
  have ht := (fraction_limit 1).mul ((hl.add hm).add hr)
  rw [show (1:ℝ)*(-(0*a^2)+2*1*0^2*a^4 + 1*1*1/6*a^6) = a^6/6 by ring] at ht
  exact ht.congr' (Eventually.of_forall fun _ => (leading_identity _ _).symm)

theorem Window.error_limit (h : Window μ a) (ha : 0 < a) (p : ℝ) :
    Tendsto (fun n => determinant n p (μ n) - (1+p^2*leading n (Real.sin (μ n)^2)))
      atTop (𝓝 0) := by
  have ht := (((h.sine ha).pow 8).mul inverse_limit).const_mul (9*p^2)
  rw [mul_zero,mul_zero] at ht
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [h.small] with n hn
  apply (determinant_bound n p (μ n) hn).trans_eq
  have hp := scale_positive n
  rw [←scale_cube]
  field_simp

theorem Window.determinant_limit (h : Window μ a) (ha : 0 < a) (p : ℝ) :
    Tendsto (fun n => determinant n p (μ n)) atTop (𝓝 (1+p^2*a^6/6)) := by
  have ht := (h.error_limit ha p).add
    (((h.leading_limit ha).const_mul (p^2)).const_add 1)
  rw [zero_add,←mul_div_assoc] at ht
  exact ht.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)

theorem Window.excess_limit (h : Window μ a) (ha : 0 < a) (p : ℝ) :
    Tendsto (fun n => excess n p (μ n)/scale n^2) atTop (𝓝 ((p*a)^2)) := by
  have ht := ((h.shear_limit ha p).pow 2).add
    (((h.determinant_limit ha p).sub_const 1).mul (inverse_limit.pow 2))
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards with n
  rw [determinant]
  ring

end Squeezing.Mixed
