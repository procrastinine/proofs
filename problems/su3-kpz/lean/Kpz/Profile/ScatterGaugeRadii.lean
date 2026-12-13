import Kpz.Profile.ScatterGaugeCasimir

/-!
# Loss of covariance between unequal scales

The exact error term from the contact estimate is small compared with
the coefficient of the mixed trace as soon as the ratio of the two
spectral radii is small. The resulting inequality has no constants
depending on the representation dimensions.
-/

noncomputable section
open Real

namespace Kpz.Profile.Cut.Contact

def radius (a u : ℝ) := Real.sqrt (u^2 + a^2)

lemma radius_nonneg (a u : ℝ) : 0 ≤ radius a u := sqrt_nonneg _
lemma radius_sq (a u : ℝ) : radius a u ^ 2 = u^2+a^2 := sq_sqrt (by positivity)
lemma radius_one {a u : ℝ} (h : 1 ≤ u^2+a^2) : 1 ≤ radius a u :=
  (Real.one_le_sqrt).mpr h

lemma cross_radius (a b u v : ℝ) : a*b+|u*v| ≤ radius a u * radius b v := by
  apply le_of_sq_le_sq _ (mul_nonneg (radius_nonneg _ _) (radius_nonneg _ _))
  rw [mul_pow,radius_sq,radius_sq,abs_mul]
  nlinarith only [sq_nonneg (a*|v|-b*|u|),
    show a^2*|v|^2 = a^2*v^2 by rw [sq_abs],
    show b^2*|u|^2 = b^2*u^2 by rw [sq_abs],
    show |u|^2*|v|^2 = u^2*v^2 by rw [sq_abs,sq_abs]]

variable {a b u v x m r z : ℝ}

lemma radius_error (ha : 1 ≤ u^2+a^2) (hb : 1 ≤ v^2+b^2) (hx : 0 ≤ x)
    (h : |m - (a^2+b^2+(u-v)^2)*x| ≤ 2*a*b*x) :
    |(u^2+a^2+(v^2+b^2)-1)*x - m| ≤ 3*radius a u * radius b v * x := by
  have hs := one_le_mul_of_one_le_of_one_le (radius_one ha) (radius_one hb)
  have h₁ := mul_le_mul_of_nonneg_right (cross_radius a b u v) hx
  have h₂ := mul_le_mul_of_nonneg_right hs hx
  have h₃ := mul_le_mul_of_nonneg_right (le_abs_self (u*v)) hx
  have h₄ := mul_le_mul_of_nonneg_right (neg_le_abs (u*v)) hx
  rw [abs_le] at h ⊢
  constructor <;> linarith only [h.1,h.2,h₁,h₂,h₃,h₄,hx]

lemma error_gain (hr : 1 ≤ r) (hz : 6*r ≤ z) (hx : 0 ≤ x)
    (h : |(r^2+z^2-1)*x-m| ≤ 3*r*z*x) :
    |(r^2+z^2-1)*x-m| ≤ 6*(r/z)*m := by
  have hp : 0 < z := by linarith
  have hm : z^2*x ≤ 2*m := by
    have h₁ : 6*r*z ≤ z^2 := by nlinarith
    have h₂ : 1 ≤ r^2 := by nlinarith
    linarith only [(abs_le.mp h).2,mul_le_mul_of_nonneg_right h₁ hx,
      mul_le_mul_of_nonneg_right h₂ hx]
  refine h.trans ?_
  rw [←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ r by linarith)]

theorem separated_radius (ha : 1 ≤ u^2+a^2) (hb : 1 ≤ v^2+b^2) (hx : 0 ≤ x)
    (h : |m - (a^2+b^2+(u-v)^2)*x| ≤ 2*a*b*x)
    (hz : 6*radius a u ≤ radius b v) :
    |(u^2+a^2+(v^2+b^2)-1)*x - m| ≤ 6*(radius a u/radius b v)*m := by
  have he := radius_error ha hb hx h
  rw [←radius_sq,←radius_sq b] at he ⊢
  exact error_gain (radius_one ha) hz hx he

end Kpz.Profile.Cut.Contact
