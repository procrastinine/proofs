module

public import Mbl.Memory.Ising
public import Mbl.Memory.Plateau

/-!
# The edge strings of the transverse Ising chain

Use sites 0 through n−1, with the left edge at 0. Outside the chain
put Z equal to zero. This convention removes the bond through the
right endpoint in each finite volume. The two strings at j are the
product of the preceding X matrices followed by Z or Y at j.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open Filter MeasureTheory Finset Mbl.Memory Mbl.Memory.Ising Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace Edge

abbrev Op (n : ℕ) := Matrix (Bits (Fin n)) (Bits (Fin n)) ℂ

def X (n j : ℕ) : Op n := if h : j < n then siteX ⟨j,h⟩ else 1
def Z (n j : ℕ) : Op n := if h : j < n then siteZ ⟨j,h⟩ else 0

/-- X string strictly to the left of the specified site. -/
def left (n : ℕ) : ℕ → Op n
  | 0 => 1
  | j+1 => left n j * X n j

def A (n j : ℕ) : Op n := left n j * Z n j
def C (n j : ℕ) : Op n := left n (j+1) * Z n j
def B (n j : ℕ) : Op n := Complex.I • C n j
def bond (n i : ℕ) : Op n := Z n i * Z n (i+1)

lemma XX (n i j : ℕ) : X n i * X n j = X n j * X n i := by
  by_cases hi : i < n
  · by_cases hj : j < n
    · simp only [X, dite_eq_left hi, dite_eq_left hj]
      ext x y
      rw [siteX_mul, siteX_mul]
      simp [siteX, flip_comm (⟨i,hi⟩ : Fin n) ⟨j,hj⟩]
    · simp [X, hj]
  · simp [X, hi]

lemma ZZ (n i j : ℕ) : Z n i * Z n j = Z n j * Z n i := by
  unfold Z
  split_ifs <;> simp [siteZ, realDiag, diagonal_mul_diagonal, mul_comm]

lemma ZX (n i j : ℕ) : Z n i * X n j =
    if i = j then -(X n j * Z n i) else X n j * Z n i := by
  by_cases hi : i < n
  · by_cases hj : j < n
    · simp only [X, Z, dite_eq_left hi, dite_eq_left hj]
      ext x y
      by_cases h : i = j
      · subst j
        rw [ite_eq_left rfl, mul_siteX, Matrix.neg_apply, siteX_mul]
        simp only [siteZ, realDiag, diagonal_apply, Ising.flip_eq_iff, spin]
        by_cases he : x = flip ⟨i,hi⟩ y
        · subst x
          cases hxy : y ⟨i,hi⟩ <;> simp [hxy]
        · simp [he]
      · have hn : (⟨i,hi⟩ : Fin n) ≠ ⟨j,hj⟩ := fun h' => h (congrArg Fin.val h')
        rw [ite_eq_right h, mul_siteX, siteX_mul]
        simp [siteZ, realDiag, diagonal_apply, Ising.flip_eq_iff, spin, flip_other hn]
    · rw [ite_eq_right (show i ≠ j by omega)]
      simp [X, hj]
  · simp [Z, hi]

lemma X_sq (n i : ℕ) : X n i * X n i = 1 := by
  unfold X
  split <;> simp [siteX_sq]

lemma Z_sq {n i : ℕ} (hi : i < n) : Z n i * Z n i = 1 := by
  simp [Z, hi, siteZ_sq]

lemma Z_zero {n i : ℕ} (hi : n ≤ i) : Z n i = 0 := by simp [Z, not_lt.mpr hi]

lemma A_zero {n i : ℕ} (hi : n ≤ i) : A n i = 0 := by rw [A, Z_zero hi, mul_zero]
lemma B_zero {n i : ℕ} (hi : n ≤ i) : B n i = 0 := by rw [B, C, Z_zero hi, mul_zero, smul_zero]

lemma X_hermitian (n i : ℕ) : (X n i).IsHermitian := by
  unfold X
  split
  · exact siteX_hermitian _
  · exact Matrix.isHermitian_one

lemma Z_hermitian (n i : ℕ) : (Z n i).IsHermitian := by
  unfold Z
  split
  · exact siteZ_hermitian _
  · exact Matrix.isHermitian_zero

lemma bond_hermitian (n i : ℕ) : (bond n i).IsHermitian := by
  change star (Z n i * Z n (i+1)) = _
  rw [star_mul, (Z_hermitian _ _).isSelfAdjoint.star_eq,
    (Z_hermitian _ _).isSelfAdjoint.star_eq, ZZ]
  rfl

lemma X_left (n i j : ℕ) : X n i * left n j = left n j * X n i := by
  induction j with
  | zero => simp [left]
  | succ j ih =>
    rw [left, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, XX n i j, Matrix.mul_assoc]

lemma Z_left (n i j : ℕ) : Z n i * left n j =
    if i < j then -(left n j * Z n i) else left n j * Z n i := by
  induction j with
  | zero => simp [left]
  | succ j ih =>
    rw [left, ← Matrix.mul_assoc, ih]
    rcases lt_trichotomy i j with h | h | h
    · rw [ite_eq_left h, ite_eq_left (by omega), neg_mul, Matrix.mul_assoc, ZX, ite_eq_right h.ne,
        Matrix.mul_assoc]
    · subst i
      simp [Matrix.mul_assoc, ZX]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), Matrix.mul_assoc, ZX, ite_eq_right h.ne',
        Matrix.mul_assoc]

lemma string_X (n k i j : ℕ) :
    left n k * Z n j * X n i =
      if j = i then -(X n i * (left n k * Z n j)) else X n i * (left n k * Z n j) := by
  rw [Matrix.mul_assoc, ZX, ← Matrix.mul_assoc (X n i), X_left, Matrix.mul_assoc]
  split <;> simp

lemma X_A (n j : ℕ) : X n j * A n j = C n j := by
  rw [A, C, left, ← Matrix.mul_assoc, X_left]

lemma X_C (n j : ℕ) : X n j * C n j = A n j := by
  rw [← X_A, ← Matrix.mul_assoc, X_sq, one_mul]

lemma bond_left (n i j : ℕ) :
    bond n i * left n j = if j = i+1 then -(left n j * bond n i) else left n j * bond n i := by
  rw [bond, Matrix.mul_assoc, Z_left]
  by_cases h : i+1 < j
  · rw [ite_eq_left h, mul_neg, ← Matrix.mul_assoc, Z_left, ite_eq_left (by omega),
      neg_mul, neg_neg, Matrix.mul_assoc, ite_eq_right (by omega)]
  rw [ite_eq_right h, ← Matrix.mul_assoc, Z_left]
  by_cases h' : i < j
  · rw [ite_eq_left h', neg_mul, Matrix.mul_assoc, ite_eq_left (by omega)]
  · rw [ite_eq_right h', Matrix.mul_assoc, ite_eq_right (by omega)]

lemma bond_string (n i j k : ℕ) :
    bond n i * (left n k * Z n j) =
      if k = i+1 then -(left n k * Z n j * bond n i) else left n k * Z n j * bond n i := by
  have hc : bond n i * Z n j = Z n j * bond n i := by
    rw [bond, Matrix.mul_assoc, ZZ n (i+1) j, ← Matrix.mul_assoc, ZZ n i j, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc, bond_left]
  split <;> simp [Matrix.mul_assoc, hc]

lemma A_bond {n i : ℕ} (hi : i+1 < n) : A n (i+1) * bond n i = C n i := by
  rw [A, bond, C, Matrix.mul_assoc, ← Matrix.mul_assoc (Z n (i+1)),
    ZZ n (i+1) i, Matrix.mul_assoc, Z_sq hi, mul_one]

lemma C_bond {n i : ℕ} (hi : i < n) : C n i * bond n i = A n (i+1) := by
  rw [A, C, bond, Matrix.mul_assoc, ← Matrix.mul_assoc (Z n i), Z_sq hi, one_mul]

end Edge

end Mbl.Limits
