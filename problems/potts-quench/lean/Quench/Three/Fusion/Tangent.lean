module

public import Quench.Three.Fusion.BC

/-!
# The finite translation factors

Two products of the shifted normalizations reduce to a tangent and
its reciprocal. These identities use no division by eigenvalues.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Complex Inversion

variable (β : Bulk ell) {t : ℂ}

theorem normW_two : normW 2 = -1 := by
  have h := normW_step (-1)
  have hm : normW (-1) = 1 := by
    simpa [normW, neg_div] using normW_one
  rw [hm, show (-1 : ℂ)+3 = 2 by norm_num] at h
  exact h

theorem tripleAngle (t : ℂ) : (Real.pi : ℂ) * t / 2 = 3 * θ t := by
  simp only [θ, ell, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

theorem sin_product (t : ℂ) :
    (normW (t-1)-1) * d (t+2) = 2 * sin (Real.pi*t/2) := by
  rw [normW_d_one, sub_add_cancel, show t-1-1 = t-2 by ring,
    show -(d (t-2)*d t)*d (t+2) = -(d (t-2)*d (t+2))*d t by ring,
    d_pair, normW_two, tripleAngle, normW_double, cos_two_mul', d, sin_three_mul]
  linear_combination 4 * sin (θ t) * sin_sq_add_cos_sq (θ t)

theorem sin_product' (t : ℂ) :
    (normW (t+1)-1) * d (t+4) = -(2 * sin (Real.pi*t/2)) := by
  have he := sin_product t
  rw [normW_d_one, sub_add_cancel, show t-1-1 = t-2 by ring] at he
  rw [normW_d_one, add_sub_cancel_right, show t+1+1 = t+2 by ring,
    show t+4 = t-2+6 by ring, d_six, ← he]
  ring

theorem cos_product (t : ℂ) :
    (normW t-1) * d (t+3) = 2 * cos (Real.pi*t/2) := by
  rw [normW_double, cos_two_mul, d_three, tripleAngle, cos_three_mul, c]
  ring

theorem scale_shift (t : ℂ) : scale (t-1) = -(scale t)⁻¹ := by
  rw [scale_tan, scale_tan, show (Real.pi : ℂ) * (t-1)/2 = -(Real.pi/2-Real.pi*t/2) by ring,
    tan_neg, tan_pi_div_two_sub]

theorem scale_product (t : ℂ) :
    (normW (t-1)-1) * d (t+2) / ((normW t-1) * d (t+3)) = scale t := by
  rw [sin_product, cos_product, mul_div_mul_left _ _ two_ne_zero, scale_tan, tan_eq_sin_div_cos]

theorem P_Q_right (h : 0 ≤ t.re) :
    P β (t-1/2) * Q β (t+3/2) = ((normW t-1) * d (t+3) / d (t+2))^2 := by
  rw [Q_outer_eq β (by simp; linarith : 3/2 ≤ (t+3/2).re), add_sub_cancel_right,
    show t+3/2-2 = t-1/2 by ring, ratio,
    show t+3/2+3/2 = t+3 by ring, show t+3/2+1/2 = t+2 by ring,
    ← mul_assoc, mul_div_cancel₀ _ (P_ne β _), div_pow, div_pow, mul_pow, mul_div_assoc]

theorem P_Q_far (h : t.re = 0) :
    P β (t-1/2) / Q β (t+5/2) = ((scale t)⁻¹)^2 := by
  rw [Q_outer_eq β (by norm_num [h] : 3/2 ≤ (t+5/2).re),
    show t+5/2-3/2 = t+1 by ring, show t+5/2-2 = t+1/2 by ring, ratio,
    show t+5/2+3/2 = t+4 by ring, show t+5/2+1/2 = t+3 by ring]
  calc
    _ = ((normW t-1)*d (t+3) / ((normW (t+1)-1)*d (t+4)))^2 := by
      rw [div_pow, div_pow, mul_pow, ← P_shift β h, mul_pow]
      simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]
      ring
    _ = _ := by
      rw [cos_product, sin_product', div_neg, neg_sq, mul_div_mul_left _ _ two_ne_zero,
        scale_tan, tan_eq_sin_div_cos, inv_div]

end Quench.Potts.Three.Spectral
end
