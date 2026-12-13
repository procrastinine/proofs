module

public import Quench.Potts.Vacuum

/-!
# The pair of normalized transfers

This is the finite row which takes a colour insertion back to the same
column. The reflection relation removes the scalar Perron factors and
turns the complementary weight into an adjoint.
-/

@[expose] public section
noncomputable section

open Matrix Finset Real
namespace Quench.Potts

theorem angle_pos {l x : ℝ} (hl : 0 ≤ l) (h : l < π/2) (hx : 0 < x) (hx' : x < 1) :
    0 < angle l x := by
  apply lt_of_le_of_ne (angle_nonneg hl h hx.le hx')
  intro hz
  have hh := complementary hl h hx hx'
  rw [← hz, mul_zero, zero_mul] at hh
  exact zero_ne_one hh

variable {C J : Type*} [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J]
  [Nonempty C] {s : Equiv.Perm J}

namespace Vacuum

variable (Ω : Vacuum s C)

def U (r : ℝ) : Matrix (J → C) (J → C) ℝ :=
  (Ω.growth r)⁻¹ • T s r

def A (r : ℝ) : Matrix (J → C) (J → C) ℝ :=
  shift s * (Ω.U r * Ω.U r)

theorem U_zero : Ω.U 0 = 1 := by
  rw [U, Ω.growth_zero, inv_one, one_smul, T_zero]

theorem A_zero : Ω.A 0 = shift s := by
  rw [A, Ω.U_zero, one_mul, mul_one]

theorem U_pos {r : ℝ} (hr : 0 < r) (b a : J → C) : 0 < Ω.U r b a :=
  mul_pos (inv_pos.mpr (Ω.growth_pos hr)) (T_pos s hr b a)

theorem U_right {r : ℝ} (hr : 0 < r) : Ω.U r *ᵥ Ω.x = Ω.x := by
  rw [U, smul_mulVec, Ω.right hr.le, smul_smul, inv_mul_cancel₀ (Ω.growth_pos hr).ne',
    one_smul]

theorem U_left {r : ℝ} (hr : 0 < r) : (Ω.U r)ᵀ *ᵥ Ω.x = Ω.x := by
  rw [U, transpose_smul, smul_mulVec, Ω.left hr, smul_smul,
    inv_mul_cancel₀ (Ω.growth_pos hr).ne', one_smul]

theorem A_right {r : ℝ} (hr : 0 < r) : Ω.A r *ᵥ Ω.x = Ω.x := by
  rw [A, ← mulVec_mulVec, ← mulVec_mulVec, Ω.U_right hr, Ω.U_right hr, Ω.shift_invariant]

theorem A_left {r : ℝ} (hr : 0 < r) : (Ω.A r)ᵀ *ᵥ Ω.x = Ω.x := by
  have ht : (shift s)ᵀ *ᵥ Ω.x = Ω.x := by
    conv_lhs => arg 2; rw [← Ω.shift_invariant]
    rw [mulVec_mulVec, shift_transpose,
      show (shift s.symm * shift s : Matrix (J → C) (J → C) ℝ) = 1 from shift_inverse s.symm,
      one_mulVec]
  rw [A, transpose_mul, transpose_mul, ← mulVec_mulVec, ht, ← mulVec_mulVec,
    Ω.U_left hr, Ω.U_left hr]

theorem U_contraction {r : ℝ} (hr : 0 < r) (y : (J → C) → ℝ) :
    (Ω.U r *ᵥ y) ⬝ᵥ (Ω.U r *ᵥ y) ≤ y ⬝ᵥ y := by
  simpa only [one_pow, one_mul] using
    Perron.contraction (a := 1) (fun i j => (Ω.U_pos hr i j).le) Ω.pos
      ((Ω.U_right hr).trans (one_smul _ _).symm) ((Ω.U_left hr).trans (one_smul _ _).symm) y

theorem A_contraction {r : ℝ} (hr : 0 < r) (y : (J → C) → ℝ) :
    (Ω.A r *ᵥ y) ⬝ᵥ (Ω.A r *ᵥ y) ≤ y ⬝ᵥ y := by
  have h (i j : J → C) : 0 ≤ Ω.A r i j := by
    rw [A, shift_mul, Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (Ω.U_pos hr _ _).le (Ω.U_pos hr _ _).le
  simpa only [one_pow, one_mul] using
    Perron.contraction (a := 1) h Ω.pos ((Ω.A_right hr).trans (one_smul _ _).symm)
      ((Ω.A_left hr).trans (one_smul _ _).symm) y

omit [Nonempty C] in
theorem U_shift (r : ℝ) : shift s * Ω.U r = Ω.U r * shift s := by
  rw [U, Matrix.mul_smul, Matrix.smul_mul, T_shift]

omit [Nonempty C] in
theorem U_commute {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    Ω.U t * Ω.U r = Ω.U r * Ω.U t := by
  rw [U, U, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    smul_smul, smul_smul, mul_comm (Ω.growth t)⁻¹, T_commute s hr ht]

omit [Nonempty C] in
theorem A_commute {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    Ω.A t * Ω.A r = Ω.A r * Ω.A t := by
  have hs (u : ℝ) : Commute (shift s) (Ω.U u) := Ω.U_shift u
  have hu : Commute (Ω.U t) (Ω.U r) := Ω.U_commute hr ht
  exact ((Commute.refl (shift s)).mul_right ((hs r).mul_right (hs r))).mul_left
    (((hs t).symm.mul_right (hu.mul_right hu)).mul_left
      ((hs t).symm.mul_right (hu.mul_right hu)))

theorem U_transpose {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hrt : q C * r * t = 1) :
    (Ω.U r)ᵀ = shift s * Ω.U t := by
  let k := (q C * r ^ 2) ^ (Fintype.card J)
  have he : (T s r)ᵀ *ᵥ Ω.x = (k * Ω.growth t) • Ω.x := by
    rw [T_transpose s hrt, smul_mulVec, ← mulVec_mulVec, Ω.right ht.le,
      mulVec_smul, Ω.shift_invariant, smul_smul]
  have hg := Perron.same_value Ω.pos (Ω.right hr.le) he
  have hn : k ≠ 0 := left_ne_zero_of_mul (hg.symm ▸ (Ω.growth_pos hr).ne')
  rw [U, U, transpose_smul, T_transpose s hrt, smul_smul, Matrix.mul_smul, hg]
  congr 1
  change (k * Ω.growth t)⁻¹ * k = _
  field_simp

theorem A_transpose {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hrt : q C * r * t = 1) :
    (Ω.A r)ᵀ = Ω.A t := by
  have hc : Commute (shift s) (Ω.U t * Ω.U t) :=
    (show Commute (shift s) (Ω.U t) from Ω.U_shift t).mul_right (Ω.U_shift t)
  rw [A, A, transpose_mul, transpose_mul, Ω.U_transpose hr ht hrt, shift_transpose,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ (Ω.U t) (shift s), ← Ω.U_shift,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (Ω.U t), Matrix.mul_assoc,
    Matrix.mul_assoc, ← Matrix.mul_assoc (shift s) (Ω.U t * Ω.U t), hc.eq,
    Matrix.mul_assoc _ (shift s), shift_inverse, mul_one]
  exact hc.eq

theorem reflection {l x : ℝ} (hq : q C = (2 * cos l)^2)
    (hl : 0 ≤ l) (h : l < π/2) (hx : 0 < x) (hx' : x < 1) :
    (Ω.U (angle l x))ᵀ = shift s * Ω.U (angle l (1-x)) ∧
    (Ω.A (angle l x))ᵀ = Ω.A (angle l (1-x)) := by
  have hr := angle_pos hl h hx hx'
  have ht := angle_pos (x := 1-x) hl h (by linarith) (by linarith)
  have hrt : q C * angle l x * angle l (1-x) = 1 := hq.symm ▸ complementary hl h hx hx'
  exact ⟨Ω.U_transpose hr ht hrt, Ω.A_transpose hr ht hrt⟩

end Vacuum
end Quench.Potts
end
