module

public import Mbl.Localization.Modes
public import Mathlib.Tactic.Linarith

/-!
# Inverting a rectangular Sylvester equation

A gap between two real spectra controls the inverse in Hilbert–Schmidt
norm, including when either matrix has internal degeneracies.
-/

@[expose] public section
noncomputable section

open Matrix Finset

namespace Mbl.Jacobi

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix I I ℝ} {B : Matrix J J ℝ}
    (U : Localization.Modes A) (V : Localization.Modes B)

/-- Spectral separation of two matrices, allowing repeated levels
within either list. -/
def CrossGap (H : ℝ) : Prop := ∀ i j, 1 ≤ H * |U.energy i - V.energy j|

namespace Sylvester

private def basis : Matrix I I ℝ := Matrix.of fun i j => U.entry j i

private lemma complete : basis U * (basis U)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact U.complete i j

private lemma orthogonal : (basis U)ᵀ * basis U = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact U.orthogonal i j

private lemma right : A * basis U = basis U * diagonal U.energy := by
  ext i j
  rw [mul_diagonal, mul_comm]
  exact congrFun (U.eigen j) i

private lemma left : (basis U)ᵀ * A = diagonal U.energy * (basis U)ᵀ := by
  calc
    _ = (basis U)ᵀ * (A * basis U) * (basis U)ᵀ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc A, complete, Matrix.mul_one]
    _ = _ := by rw [right, ← Matrix.mul_assoc, orthogonal, Matrix.one_mul]

private def block (X : Matrix I J ℝ) := (basis U)ᵀ * X * basis V

private lemma transform (X : Matrix I J ℝ) (i : I) (j : J) :
    block U V (A * X - X * B) i j = (U.energy i - V.energy j) * block U V X i j := by
  have he : block U V (A * X - X * B) =
      diagonal U.energy * block U V X - block U V X * diagonal V.energy := by
    unfold block
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc (basis U)ᵀ A,
      left, Matrix.mul_assoc _ (X * B), Matrix.mul_assoc X B, right]
    simp only [Matrix.mul_assoc]
  rw [he, Matrix.sub_apply, diagonal_mul, mul_diagonal, sub_mul, mul_comm _ (V.energy j)]

omit [DecidableEq I] [DecidableEq J] in
private lemma norm_sq (X : Matrix I J ℝ) :
    (Xᵀ * X).trace = ∑ j, ∑ i, X i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply, sq]

private lemma isometry (X : Matrix I J ℝ) :
    ∑ j, ∑ i, block U V X i j ^ 2 = ∑ j, ∑ i, X i j ^ 2 := by
  rw [← norm_sq, ← norm_sq, block, transpose_mul, transpose_mul, transpose_transpose,
    ← Matrix.mul_assoc, trace_mul_cycle]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (basis V), complete, Matrix.one_mul,
    ← Matrix.mul_assoc (basis U), complete, Matrix.one_mul]

variable {U V} {H b : ℝ}

/-- The Hilbert–Schmidt bound with constant precisely the inverse
cross-spectrum distance. -/
theorem bound (h : CrossGap U V H) (X : Matrix I J ℝ) :
    ∑ j, ∑ i, X i j ^ 2 ≤ H ^ 2 * ∑ j, ∑ i, (A * X - X * B) i j ^ 2 := by
  rw [← isometry U V X, ← isometry U V (A * X - X * B), Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [transform U V, mul_pow, ← mul_assoc]
  apply le_mul_of_one_le_left (sq_nonneg _)
  have hh := one_le_pow₀ (h i j) (n := 2)
  rw [mul_pow, sq_abs] at hh
  exact hh

/-- An entrywise version for two principal restrictions, both of
dimension at most n. -/
theorem entry {n : ℕ} (h : CrossGap U V H) (hH : 0 ≤ H) (hb : 0 ≤ b)
    (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n)
    {X : Matrix I J ℝ} (hx : ∀ i j, |(A * X - X * B) i j| ≤ b) (i : I) (j : J) :
    |X i j| ≤ H * n * b := by
  have he : X i j ^ 2 ≤ ∑ j, ∑ i, X i j ^ 2 :=
    (single_le_sum (f := fun i => X i j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans
      (single_le_sum (f := fun j => ∑ i, X i j ^ 2)
        (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ j))
  have hm : ∑ j, ∑ i, (A * X - X * B) i j ^ 2 ≤ (n:ℝ)^2 * b^2 := by
    calc
      _ ≤ ∑ _j : J, ∑ _i : I, b ^ 2 := by
        refine sum_le_sum fun j _ => sum_le_sum fun i _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hx i j) _
      _ = (Fintype.card J : ℝ) * (Fintype.card I * b^2) := by
        rw [sum_const, sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ _ := by
        rw [← mul_assoc, sq (n:ℝ)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.mpr hj) (Nat.cast_le.mpr hi)
          (by positivity) (by positivity)) (sq_nonneg _)
  have hh := (he.trans (bound h X)).trans (mul_le_mul_of_nonneg_left hm (sq_nonneg H))
  rw [← mul_assoc, ← mul_pow, ← mul_pow] at hh
  exact abs_le.mpr (abs_le_of_sq_le_sq' hh (by positivity))

end Sylvester

end Mbl.Jacobi
