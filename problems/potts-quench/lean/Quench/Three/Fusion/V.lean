module

public import Quench.Three.Fusion.Level

/-!
# The entire transfer eigenvalue and its phase

Each common eigenline gives an entire scalar function after removing half
the translation phase. It has period six and is real on the centre line.
Products with a transposed transfer have no residual translation phase.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Complex

variable {n : ℕ}

theorem d_six (t : ℂ) : d (t+6) = -d t := by
  have h : θ (t+6) = θ t + (Real.pi : ℂ) := by
    simp only [θ, ell, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  rw [d, d, h, sin_add_pi, mul_neg]

theorem d_star (t : ℂ) : d (star t) = star (d t) := by
  unfold d θ
  rw [star_mul, star_ofNat, Complex.star_def, ← sin_conj, map_mul, conj_ofReal, mul_comm]

theorem d_zero : d 0 = 0 := by simp [d, θ]

theorem d_one : d 1 = 1 := by
  simp only [d, θ, mul_one, sin_atom]
  norm_num

theorem d_diff : Differentiable ℂ d := by unfold d θ; fun_prop

theorem hat_diff (n : ℕ) (a b : Configuration n) :
    Differentiable ℂ fun t => hat n t a b := by
  simp only [hat, homogeneous, Matrix.of_apply]
  exact Differentiable.fun_finsetProd fun i _ => by unfold d θ; fun_prop

theorem hat_six (n : ℕ) (t : ℂ) : hat n (t+6) = hat n t := by
  have he : d (1-(t+6)) = -d (1-t) := by
    have h := d_six (1-(t+6))
    rw [show 1-(t+6)+6 = 1-t by ring] at h
    rw [h, neg_neg]
  rw [hat, hat, he, d_six, neg_div, ← neg_one_mul (d (1-t)), ← neg_one_mul (d t/D₃),
    homogeneous_mul, Fintype.card_fin, pow_mul]
  norm_num

theorem hat_star (n : ℕ) (s : ℂ) :
    (hat n s)ᴴ = (hat n (star s))ᵀ := by
  have h : star (1-s) = 1-star s := by rw [star_sub, star_one]
  have e : star D₃ = D₃ := by simp [D₃]
  rw [hat, hat, homogeneous_conj, ← d_star, h, star_div₀, ← d_star, e]

theorem hat_zero (n : ℕ) : hat n 0 = 1 := by
  rw [hat, sub_zero, d_zero, d_one, zero_div, homogeneous_one]
  rw [← Complex.ofReal_zero, transfer_ofReal, T_zero]
  ext a b
  simp [Matrix.one_apply, apply_ite Complex.ofReal]

theorem hat_translated (n : ℕ) (t : ℂ) :
    (hat n t)ᵀ = (shift (finRotate n)).map Complex.ofReal * hat n (1-t) := by
  ext b a
  rw [hat_transpose, complex_shift_mul]

namespace Level

variable (L : Level n)

def phase : ℂ := exp (-(L.momentum * I)/2)

def V (t : ℂ) := L.phase * L.value (hat n t)

theorem phase_ne : L.phase ≠ 0 := exp_ne_zero _

theorem phase_sq : L.phase ^ 2 = L.value ((shift (finRotate n)).map Complex.ofReal) := by
  rw [phase, L.shift_exp, sq, ← exp_add]
  congr 1
  ring

theorem phase_reflect :
    L.phase * L.value ((shift (finRotate n).symm).map Complex.ofReal) = star L.phase := by
  rw [L.physical_shift_exp, phase, ← exp_add, Complex.star_def, ← exp_conj]
  simp only [map_div₀, map_neg, map_mul, map_ofNat, conj_ofReal, conj_I]
  congr 1
  ring

theorem V_diff : Differentiable ℂ L.V :=
  (L.differentiable_value (hat_diff n)).const_mul _

theorem V_zero : L.V 0 = L.phase := by rw [V, hat_zero, L.value_one, mul_one]

theorem V_six (t : ℂ) : L.V (t+6) = L.V t := by rw [V, hat_six, V]

theorem hat_action (t : ℂ) : hat n t *ᵥ L.v = L.value (hat n t) • L.v :=
  L.homogeneous_eigen _ _

theorem hat_adjoint (t : ℂ) :
    (hat n t)ᴴ *ᵥ L.v = star (L.value (hat n t)) • L.v :=
  L.homogeneous_adjoint _ _

theorem transpose_value (t : ℂ) :
    L.value ((hat n t)ᵀ) =
      L.value ((shift (finRotate n)).map Complex.ofReal) * L.value (hat n (1-t)) := by
  rw [hat_translated, L.value_mul _ (L.hat_action _)]

theorem V_reflect (t : ℂ) : L.V (1-star t) = star (L.V t) := by
  have he : L.value (hat n (1-star t)) =
      L.value ((shift (finRotate n).symm).map Complex.ofReal) * star (L.value (hat n t)) := by
    rw [← L.value_eq (L.hat_adjoint t), hat_star, L.transpose_value, ← mul_assoc,
      mul_comm _ (L.value ((shift (finRotate n)).map Complex.ofReal)),
      L.shift_inverse_value, one_mul]
  rw [V, V, he, ← mul_assoc, L.phase_reflect, star_mul, mul_comm]

theorem V_pair (s t : ℂ) :
    L.value ((hat n s)ᵀ * hat n t) = L.V (1-s) * L.V t := by
  rw [L.value_mul _ (L.hat_action t), L.transpose_value, ← L.phase_sq, V, V]
  ring

end Level

end Quench.Potts.Three.Spectral
end
