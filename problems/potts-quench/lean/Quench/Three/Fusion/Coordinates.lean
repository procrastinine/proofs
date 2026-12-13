module

public import Quench.Three.Fusion.V

/-!
# Eigenvalue formulas for the fused transfers

The inversion remainder and the two-row transfer yield the meromorphic
functions used for level selection. All denominator identities below
hold off the real axis, hence on both open half-planes.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Complex

variable {n : ℕ} {t : ℂ}

def f (n : ℕ) (t : ℂ) := d t ^ (2*n)

theorem f_neg (n : ℕ) (t : ℂ) : f n (-t) = f n t := by
  rw [f, f, d_neg, Even.neg_pow (even_two_mul _)]

theorem f_ne (n : ℕ) (h : t.im ≠ 0) : f n t ≠ 0 := pow_ne_zero _ (d_ne h)

theorem normW_double (t : ℂ) : normW t = 2 * Complex.cos (2*θ t) := by
  have h : (Real.pi : ℂ) * t / 3 = 2 * θ t := by
    simp only [θ, ell, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  rw [normW, h]

theorem d_pair (t s : ℂ) : d (t-s) * d (t+s) = normW s - normW t := by
  rw [d, d, show θ (t-s) = θ t - θ s by unfold θ; ring,
    show θ (t+s) = θ t + θ s by unfold θ; ring, sin_sub, sin_add,
    normW_double, normW_double, cos_two_mul, cos_two_mul]
  ring_nf
  simp only [sin_sq]
  ring

theorem f_pair (n : ℕ) (t s : ℂ) :
    f n (t-s) * f n (t+s) = (normW t - normW s)^(2*n) := by
  rw [f, f, ← mul_pow, d_pair, ← neg_sub (normW t), Even.neg_pow (even_two_mul _)]

theorem normW_one : normW 1 = 1 := by
  rw [normW_double, θ, mul_one, cos_two_mul, cos_atom, div_pow, D₃_sq]
  norm_num

theorem normW_mid : normW (3/2) = 0 := by
  rw [normW, show (Real.pi : ℂ) * (3/2) / 3 = Real.pi/2 by ring, cos_pi_div_two, mul_zero]

theorem normW_step (t : ℂ) : normW (t+3) = -normW t := by
  rw [normW, normW, show (Real.pi : ℂ) * (t+3) / 3 = Real.pi * t/3 + Real.pi by ring,
    cos_add_pi, mul_neg]

theorem y_matrix (n : ℕ) (hm : d (t-1) ≠ 0) (hp : d (t+1) ≠ 0) :
    (hat n (-t))ᵀ * hat n t = (f n (t-1) * f n (t+1)) • (1 + Y n t) := by
  have h₁ : d (1- -t) ≠ 0 := by rw [show 1- -t = t+1 by ring]; exact hp
  have h₂ : d (1-t) ≠ 0 := by rw [show 1-t = -(t-1) by ring, d_neg]; exact neg_ne_zero.mpr hm
  rw [hat_transfer_of_ne n h₁, hat_transfer_of_ne n h₂,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Y, remainder, add_sub_cancel, sub_neg_eq_add, add_comm (1 : ℂ) t, mul_comm]
  rw [show d (1-t) ^ (2*n) = f n (t-1) by
    rw [show 1-t = -(t-1) by ring]
    exact f_neg n _]
  rfl

namespace Level

variable (L : Level n)

theorem y_regular (h₁ : d (t-1) ≠ 0) (h₂ : d (t+1) ≠ 0) :
    L.y t = L.V t * L.V (t+1) / (f n (t-1) * f n (t+1)) - 1 := by
  have hm := L.V_pair (-t) t
  rw [y_matrix n h₁ h₂, L.value_smul, L.value_add, L.value_one,
    sub_neg_eq_add, add_comm (1 : ℂ) t, mul_comm (L.V _)] at hm
  have hn : f n (t-1) * f n (t+1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h₁) (pow_ne_zero _ h₂)
  rw [← hm, mul_div_cancel_left₀ _ hn, add_sub_cancel_left, y]

theorem y_formula (h : t.im ≠ 0) :
    L.y t = L.V t * L.V (t+1) / (f n (t-1) * f n (t+1)) - 1 :=
  L.y_regular (d_ne (show (t-1).im ≠ 0 by simpa using h))
    (d_ne (show (t+1).im ≠ 0 by simpa using h))

theorem z_formula (h : t.im ≠ 0) :
    L.z t = L.V (t+3) * L.V (t+4) / (f n (t+2) * f n (t+4)) - 1 := by
  have he := L.y_formula (show (t+3).im ≠ 0 by simpa using h)
  rw [show t+3+1 = t+4 by ring, show t+3-1 = t+2 by ring] at he
  exact he

theorem w_formula (t : ℂ) :
    L.w t = parityFactor n * (L.V (t+1/2) * L.V (t+7/2) / (f n (t-3/2) * f n (t+3/2))) := by
  rw [w, Wpair, L.value_smul, L.value_smul, L.V_pair, show 1-(1/2-t) = t+1/2 by ring,
    f_pair, normW_mid, sub_zero]
  ring

theorem w_action (t : ℂ) : Wpair n t *ᵥ L.v = L.w t • L.v := by
  rw [w, Wpair, L.value_smul, L.value_smul, L.value_mul _ (L.hat_action _),
    L.transpose_value, hat_translated, Matrix.smul_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    L.hat_action, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, L.hat_action,
    Matrix.mulVec_smul, L.shift_eigen]
  simp only [smul_smul]
  congr 1
  ring

end Level

end Quench.Potts.Three.Spectral
end
