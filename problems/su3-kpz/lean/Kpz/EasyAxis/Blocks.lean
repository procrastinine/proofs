import Kpz.Rows.Entries

/-!
# Operators on an auxiliary space and a spin one-half

An operator on `ℂ^α ⊗ ℂ²` is a two by two matrix with entries in `End(ℂ^α)`. The Lax operator of
the XXZ chain has only diagonal matrices and one raising and one lowering matrix as entries.
This file contains the rules for products, adjoints and partial traces of such block matrices, and
the algebra of the diagonal, raising and lowering matrices.

The basis of the auxiliary space with `s+1` states is labelled by `k = 0, …, s`. For a function
`f` on `ℕ` the matrix `dia s f` has the diagonal entries `f 0, …, f s`.
-/

noncomputable section

open Matrix Finset Kpz.Lax
open scoped Kronecker ComplexConjugate

namespace Kpz.EasyAxis

open Kpz.CurrentBound Kpz.LaxFamily Kpz.Rows

/-! ### Two by two blocks -/

section Blocks

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The operator on `ℂ^α ⊗ ℂ²` with the blocks `A, B` in the first and `C, D` in the second row. -/
def blk (A B C D : Matrix α α ℂ) : Matrix (α × Fin 2) (α × Fin 2) ℂ :=
  Matrix.of fun p p' => (![![A, B], ![C, D]] : Fin 2 → Fin 2 → Matrix α α ℂ) p.2 p'.2 p.1 p'.1

variable (A B C D A' B' C' D' : Matrix α α ℂ)

lemma blk_mul : blk A B C D * blk A' B' C' D'
    = blk (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D') := by
  ext ⟨i, a⟩ ⟨i', b⟩
  fin_cases a <;> fin_cases b <;>
    simp [blk, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_add_distrib]

omit [Fintype α] [DecidableEq α] in
lemma blk_conjTranspose : (blk A B C D)ᴴ = blk Aᴴ Cᴴ Bᴴ Dᴴ := by
  ext ⟨i, a⟩ ⟨i', b⟩
  fin_cases a <;> fin_cases b <;> simp [blk]

omit [Fintype α] [DecidableEq α] in
lemma blk_add : blk A B C D + blk A' B' C' D' = blk (A + A') (B + B') (C + C') (D + D') := by
  ext ⟨i, a⟩ ⟨i', b⟩
  fin_cases a <;> fin_cases b <;> simp [blk]

omit [Fintype α] [DecidableEq α] in
lemma blk_neg : -blk A B C D = blk (-A) (-B) (-C) (-D) := by
  ext ⟨i, a⟩ ⟨i', b⟩
  fin_cases a <;> fin_cases b <;> simp [blk]

omit [Fintype α] [DecidableEq α] in
lemma blk_smul (c : ℂ) : c • blk A B C D = blk (c • A) (c • B) (c • C) (c • D) := by
  ext ⟨i, a⟩ ⟨i', b⟩
  fin_cases a <;> fin_cases b <;> simp [blk]

lemma blk_one : (1 : Matrix (α × Fin 2) (α × Fin 2) ℂ) = blk 1 0 0 1 := by
  ext ⟨i, a⟩ ⟨i', b⟩
  fin_cases a <;> fin_cases b <;> simp [blk, Matrix.one_apply]

lemma blk_aux (M : Matrix α α ℂ) : auxHom α (Fin 2) M = blk M 0 0 M := by
  ext ⟨i, a⟩ ⟨i', b⟩
  fin_cases a <;> fin_cases b <;> simp [blk, auxHom_apply, kronecker_apply]

lemma blk_site (u v : ℂ) :
    siteHom α (Fin 2) !![u, 0; 0, v] = blk (u • 1) 0 0 (v • 1) := by
  ext ⟨i, a⟩ ⟨i', b⟩
  fin_cases a <;> fin_cases b <;> simp [blk, siteHom_apply, kronecker_apply, mul_comm]

omit [Fintype α] [DecidableEq α] in
lemma ptrS_blk : ptrS (blk A B C D) = (2 : ℂ)⁻¹ • (A + D) := by
  ext i i'
  simp [ptrS, blk, Fin.sum_univ_two]

omit [Fintype α] [DecidableEq α] in
@[simp] lemma ent_blk₀₀ : ent (blk A B C D) 0 0 = A := rfl
omit [Fintype α] [DecidableEq α] in
@[simp] lemma ent_blk₀₁ : ent (blk A B C D) 0 1 = B := rfl
omit [Fintype α] [DecidableEq α] in
@[simp] lemma ent_blk₁₀ : ent (blk A B C D) 1 0 = C := rfl
omit [Fintype α] [DecidableEq α] in
@[simp] lemma ent_blk₁₁ : ent (blk A B C D) 1 1 = D := rfl

end Blocks

/-! ### Diagonal, raising and lowering matrices -/

section Ladder

variable {s : ℕ}

/-- The diagonal matrix with entries `f 0, …, f s`. -/
def dia (s : ℕ) (f : ℕ → ℂ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ :=
  Matrix.diagonal fun k => f k

/-- The raising matrix, with the entry `r k` from `k` to `k+1`. -/
def raise (s : ℕ) (r : ℕ → ℝ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ :=
  fun i j => if (i : ℕ) = j + 1 then (r j : ℂ) else 0

/-- The lowering matrix, the adjoint of `raise`. -/
def lower (s : ℕ) (r : ℕ → ℝ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ :=
  fun i j => if (j : ℕ) = i + 1 then (r i : ℂ) else 0

lemma dia_congr {f g : ℕ → ℂ} (h : ∀ k ≤ s, f k = g k) : dia s f = dia s g := by
  unfold dia; congr 1; funext k; exact h k (by omega)

lemma dia_mul (f g : ℕ → ℂ) : dia s f * dia s g = dia s fun k => f k * g k := by
  unfold dia; rw [Matrix.diagonal_mul_diagonal]

lemma dia_add (f g : ℕ → ℂ) : dia s f + dia s g = dia s fun k => f k + g k := by
  unfold dia; rw [Matrix.diagonal_add]

lemma dia_sub (f g : ℕ → ℂ) : dia s f - dia s g = dia s fun k => f k - g k := by
  unfold dia; rw [Matrix.diagonal_sub]

lemma dia_smul (c : ℂ) (f : ℕ → ℂ) : c • dia s f = dia s fun k => c * f k := by
  unfold dia; rw [← Matrix.diagonal_smul]; rfl

lemma dia_one : (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ) = dia s fun _ => 1 := by
  unfold dia; exact Matrix.diagonal_one.symm

lemma dia_zero : (0 : Matrix (Fin (s + 1)) (Fin (s + 1)) ℂ) = dia s fun _ => 0 := by
  unfold dia; exact Matrix.diagonal_zero.symm

lemma dia_conjTranspose (f : ℕ → ℂ) : (dia s f)ᴴ = dia s fun k => conj (f k) := by
  unfold dia; rw [Matrix.diagonal_conjTranspose]; rfl

lemma trace_dia (f : ℕ → ℂ) : trace (dia s f) = ∑ k ∈ range (s + 1), f k := by
  unfold dia; rw [Matrix.trace_diagonal, Fin.sum_univ_eq_sum_range fun k => f k]

lemma raise_conjTranspose (r : ℕ → ℝ) : (raise s r)ᴴ = lower s r := by
  ext i j
  simp only [raise, lower, conjTranspose_apply]
  split_ifs <;> simp

lemma lower_conjTranspose (r : ℕ → ℝ) : (lower s r)ᴴ = raise s r := by
  rw [← raise_conjTranspose, conjTranspose_conjTranspose]

/-- `f(S^z) S^+ = S^+ f(S^z + 1)`. -/
lemma dia_raise (r : ℕ → ℝ) (f : ℕ → ℂ) :
    dia s f * raise s r = raise s r * dia s fun k => f (k + 1) := by
  ext i j
  simp only [dia, Matrix.diagonal_mul, Matrix.mul_diagonal, raise]
  split_ifs with h
  · rw [h, mul_comm]
  · simp

/-- `S^- f(S^z) = f(S^z + 1) S^-`. -/
lemma lower_dia (r : ℕ → ℝ) (f : ℕ → ℂ) :
    lower s r * dia s f = dia s (fun k => f (k + 1)) * lower s r := by
  ext i j
  simp only [dia, Matrix.diagonal_mul, Matrix.mul_diagonal, lower]
  split_ifs with h
  · rw [h, mul_comm]
  · simp

/-- `S^- f(S^z) S^+` is diagonal; the coefficient `u = r²` vanishes at the top state. -/
lemma lower_dia_raise {r u : ℕ → ℝ} (hu : ∀ k ≤ s, r k ^ 2 = u k) (h₀ : u s = 0) (f : ℕ → ℂ) :
    lower s r * dia s f * raise s r = dia s fun k => (u k : ℂ) * f (k + 1) := by
  have h : lower s r * dia s f = Matrix.of fun i j : Fin (s + 1) =>
      if (j : ℕ) = i + 1 then (r i : ℂ) * f j else 0 := by
    ext i j
    simp only [dia, Matrix.mul_diagonal, lower, ite_mul, zero_mul, Matrix.of_apply]
  rw [h]
  ext i j
  simp only [raise, Matrix.mul_apply, dia, Matrix.diagonal_apply, Matrix.of_apply]
  by_cases hi : (i : ℕ) + 1 < s + 1
  · rw [Finset.sum_eq_single (⟨i + 1, hi⟩ : Fin (s + 1)) (fun l _ hl => by
      rw [ite_eq_right fun h => hl (Fin.ext h), zero_mul]) (by simp)]
    simp only [if_true]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl, ← hu i (by omega)]
      push_cast; ring
    · rw [ite_eq_right hij, ite_eq_right fun h => hij (Fin.ext (by omega)), mul_zero]
  · have hs : (i : ℕ) = s := by omega
    rw [Finset.sum_eq_zero fun l _ => by rw [ite_eq_right (by omega), zero_mul], hs, h₀]
    simp

/-- `S^+ f(S^z) S^-` is diagonal; the coefficient `u' k = r(k-1)²` vanishes at `k = 0`. -/
lemma raise_dia_lower {r u' : ℕ → ℝ} (h₀ : u' 0 = 0) (h₁ : ∀ k < s, u' (k + 1) = r k ^ 2)
    (f : ℕ → ℂ) :
    raise s r * dia s f * lower s r = dia s fun k => (u' k : ℂ) * f (k - 1) := by
  have h : raise s r * dia s f = Matrix.of fun i j : Fin (s + 1) =>
      if (i : ℕ) = j + 1 then (r j : ℂ) * f j else 0 := by
    ext i j
    simp only [dia, Matrix.mul_diagonal, raise, ite_mul, zero_mul, Matrix.of_apply]
  rw [h]
  ext i j
  simp only [lower, Matrix.mul_apply, dia, Matrix.diagonal_apply, Matrix.of_apply]
  obtain ⟨i, hi⟩ := i
  rcases i with _ | i
  · rw [Finset.sum_eq_zero fun l _ => by rw [ite_eq_right (by simp), zero_mul]]
    simp [h₀]
  · rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin (s + 1)) (fun l _ hl => by
      rw [ite_eq_right fun h => hl (Fin.ext (by simp only at h ⊢; omega)), zero_mul]) (by simp)]
    by_cases hij : (j : ℕ) = i + 1
    · have : (⟨i + 1, hi⟩ : Fin (s + 1)) = j := Fin.ext hij.symm
      simp only [hij, this, if_true, h₁ i (by omega), Nat.add_sub_cancel]
      push_cast
      ring
    · rw [ite_eq_right hij, mul_zero, ite_eq_right fun h : (⟨i + 1, hi⟩ : Fin (s + 1)) = j =>
        hij (by rw [← h])]

lemma lower_raise {r u : ℕ → ℝ} (hu : ∀ k ≤ s, r k ^ 2 = u k) (h₀ : u s = 0) :
    lower s r * raise s r = dia s fun k => (u k : ℂ) := by
  have h := lower_dia_raise hu h₀ fun _ => 1
  rw [← dia_one, Matrix.mul_one] at h
  simpa using h

lemma raise_lower {r u' : ℕ → ℝ} (h₀ : u' 0 = 0) (h₁ : ∀ k < s, u' (k + 1) = r k ^ 2) :
    raise s r * lower s r = dia s fun k => (u' k : ℂ) := by
  have h := raise_dia_lower h₀ h₁ fun _ => 1
  rw [← dia_one, Matrix.mul_one] at h
  simpa using h

end Ladder

end Kpz.EasyAxis
