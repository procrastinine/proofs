module

public import Quench.Potts.Pair

/-!
# Time evolution at the endpoint of the normalized pair

The derivative of the Perron normalization subtracts the ground-state energy.
A pair of staggered rows has twice the infinitesimal time of one row.
-/

@[expose] public section
noncomputable section

open Matrix Finset Real
namespace Quench.Potts.Vacuum

variable {C J : Type*} [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J]
  [Nonempty C] {s : Equiv.Perm J} (Ω : Vacuum s C)

/-- The Hamiltonian with its bottom energy subtracted. -/
def centred : Matrix (J → C) (J → C) ℝ :=
  H s - Ω.energy • (1 : Matrix (J → C) (J → C) ℝ)

theorem centred_pos (y : (J → C) → ℝ) : 0 ≤ y ⬝ᵥ (Ω.centred *ᵥ y) := by
  rw [centred, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  exact sub_nonneg.mpr (Ω.ground y)

omit [Nonempty C] in
theorem growth_deriv : HasDerivAt Ω.growth (Ω.value (G s)) 0 := by
  suffices h : HasDerivAt (fun r => Ω.x ⬝ᵥ (T s r *ᵥ Ω.x))
      (Ω.x ⬝ᵥ (G s *ᵥ Ω.x)) 0 from h.div_const _
  exact HasDerivAt.fun_sum (u := univ) fun i _ =>
    (HasDerivAt.fun_sum (u := univ) fun j _ =>
      (T_deriv s i j).mul_const (Ω.x j)).const_mul (Ω.x i)

theorem U_deriv (b a : J → C) :
    HasDerivAt (fun r => Ω.U r b a) (-Ω.centred b a) 0 := by
  have h := (T_deriv s b a).fun_div Ω.growth_deriv (by rw [Ω.growth_zero]; exact one_ne_zero)
  rw [Ω.growth_zero, T_zero, mul_one, one_pow, div_one] at h
  convert h using 1
  · ext r
    rw [U, Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
  · conv_rhs => lhs; rw [G, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [centred, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, energy]
    ring

theorem square_deriv (b a : J → C) :
    HasDerivAt (fun r => (Ω.U r * Ω.U r) b a) (-2 * Ω.centred b a) 0 := by
  have h := HasDerivAt.fun_sum (u := univ) fun j _ =>
    (Ω.U_deriv b j).fun_mul (Ω.U_deriv j a)
  rw [Ω.U_zero, sum_add_distrib] at h
  have h₁ : ∑ j, -Ω.centred b j * (1 : Matrix (J → C) (J → C) ℝ) j a = -Ω.centred b a := by
    change ((-Ω.centred) * (1 : Matrix (J → C) (J → C) ℝ)) b a = _
    rw [mul_one]; rfl
  have h₂ : ∑ j, (1 : Matrix (J → C) (J → C) ℝ) b j * -Ω.centred j a = -Ω.centred b a := by
    change ((1 : Matrix (J → C) (J → C) ℝ) * -Ω.centred) b a = _
    rw [one_mul]; rfl
  rw [h₁, h₂, show -Ω.centred b a + -Ω.centred b a = -2 * Ω.centred b a by ring] at h
  exact h

theorem endpoint {l : ℝ} (hl : 0 ≤ l) (h : l < π/2) (b a : J → C) :
    HasDerivAt (fun x => (shift s.symm * Ω.A (angle l x) :
      Matrix (J → C) (J → C) ℝ) b a) (-2 * clock l * Ω.centred b a) 0 := by
  have he : (shift s.symm * shift s : Matrix (J → C) (J → C) ℝ) = 1 :=
    shift_inverse s.symm
  have hd : HasDerivAt (fun r => (Ω.U r * Ω.U r) b a) (-2 * Ω.centred b a) (angle l 0) :=
    by rw [angle_zero]; exact Ω.square_deriv b a
  simp only [A, ← Matrix.mul_assoc (shift s.symm) (shift s), he, one_mul]
  rw [mul_right_comm]
  exact hd.comp 0 (angle_deriv hl h)

end Quench.Potts.Vacuum
end
