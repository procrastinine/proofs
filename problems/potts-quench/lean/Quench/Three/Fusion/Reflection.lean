module

public import Quench.Three.Fusion.Bounds
public import Quench.Potts.EntireRow

/-!
# Reflection of the fused eigenvalues

The normalized entire transfer at three colours agrees with the row
used for every other number of colours. Reflection across the imaginary
axis holds for the fused eigenvalues on any charged or neutral line.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Inversion

variable {n : ℕ} {t : ℂ}

theorem amplitude_three (z : ℂ) : amplitude ell z = d z := by
  simp only [amplitude, wave, ite_eq_right ell_pos.ne', mul_one, sin_atom, d, θ]
  ring

theorem hat_entire (n : ℕ) (z : ℂ) :
    hat n z = entireRow Colour (finRotate n) ell z := by
  have hc : 2 * (Real.cos ell : ℂ) = D₃ := by
    rw [Complex.ofReal_cos, cos_atom]
    ring
  rw [entireRow, amplitude_three, amplitude_three, hc, hat]

theorem weight_six (t : ℂ) : weight ell (t+6) = weight ell t := by
  have he : d (1-(t+6)) = -d (1-t) := by
    have h := d_six (1-(t+6))
    rw [show 1-(t+6)+6 = 1-t by ring] at h
    rw [h, neg_neg]
  rw [weight_d, weight_d, he, d_six, neg_div, neg_div_neg_eq]

theorem normW_star (z : ℂ) : normW (-star z) = star (normW z) := by
  rw [normW, normW, mul_neg, neg_div, Complex.cos_neg, star_mul, star_ofNat,
    Complex.star_def, ← Complex.cos_conj, map_div₀, map_mul, Complex.conj_ofReal,
    map_ofNat, mul_comm]

namespace Level

variable (L : Level n)

theorem V_entire (t : ℂ) :
    L.V t = L.phase * L.entireValue ell t := by
  rw [V, hat_entire, RowLine.entireValue]

theorem y_six (t : ℂ) : L.y (t+6) = L.y t := by
  have he := weight_six (-(t+6))
  rw [show -(t+6)+6 = -t by ring] at he
  rw [y, Y, weight_six, ← he]
  rfl

theorem y_reflect (t : ℂ) : L.y (-star t) = star (L.y t) := by
  rw [y, y, Y, Y, L.value_eq (L.remainder_eigen _ _), L.value_eq (L.remainder_eigen _ _),
    neg_neg, weight_conjugate, star_star, star_sub, star_mul, star_star, star_one,
    ← star_neg, ← weight_conjugate]

theorem z_reflect (t : ℂ) : L.z (-star t) = star (L.z t) := by
  change L.y (-star t+3) = star (L.y (t+3))
  rw [← L.y_reflect, ← L.y_six (-star (t+3)), star_add, star_ofNat,
    show -(star t+3)+6 = -star t+3 by ring]

theorem w_reflect (t : ℂ) : L.w (-star t) = star (L.w t) := by
  have hw (s : ℂ) : L.w s = parityFactor n * (L.V (s+1/2) * L.V (s+7/2) / normW s ^ (2*n)) := by
    rw [L.w_formula, f_pair, normW_mid, sub_zero]
  rw [hw, hw, star_mul', parityFactor_star, star_div₀, star_mul, star_pow, ← normW_star,
    ← L.V_reflect, ← L.V_reflect, ← L.V_six (1-star (t+7/2))]
  simp only [star_add, star_div₀, star_ofNat, star_one]
  rw [show 1-(star t+7/2)+6 = -star t+7/2 by ring,
    show 1-(star t+1/2) = -star t+1/2 by ring, mul_comm (L.V _)]

theorem real_on_axis (h : t.re = 0) :
    (L.y t).im = 0 ∧ (L.z t).im = 0 ∧ (L.w t).im = 0 := by
  have he : -star t = t := by apply Complex.ext <;> simp [h]
  exact ⟨Complex.conj_eq_iff_im.mp ((L.y_reflect t).symm.trans (congrArg L.y he)),
    Complex.conj_eq_iff_im.mp ((L.z_reflect t).symm.trans (congrArg L.z he)),
    Complex.conj_eq_iff_im.mp ((L.w_reflect t).symm.trans (congrArg L.w he))⟩

end Level

end Quench.Potts.Three.Spectral
end
