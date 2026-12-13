module

public import Quench.Potts.RingTrace
public import Quench.Matrices.Balanced
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Trace estimates from Gram factorizations

The estimates follow by summing scalar Cauchy–Schwarz over columns.
They apply to arbitrary real matrices given as products with their
transposes.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Heat

open Matrix
universe u
variable {I : Type u} [Fintype I] {J K : Type*} [Fintype J] [Fintype K]

/-- A real Gram matrix, with any finite number of columns in the factor. -/
def Gram (A : Matrix I I ℝ) : Prop :=
  ∃ (L : Type u) (_ : Fintype L) (U : Matrix I L ℝ), A = U * Uᵀ

theorem trace_gram (U : Matrix I J ℝ) : trace (U * Uᵀ) = ∑ j, ∑ i, (U i j)^2 := by
  rw [sum_comm]
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]

theorem trace_gram_mul (U : Matrix I J ℝ) (V : Matrix I K ℝ) :
    trace ((U * Uᵀ) * (V * Vᵀ)) ≤ trace (U * Uᵀ) * trace (V * Vᵀ) := by
  have he : trace ((U * Uᵀ) * (V * Vᵀ)) = trace ((Vᵀ * U) * (Vᵀ * U)ᵀ) := by
    rw [← Matrix.mul_assoc, trace_mul_cycle, transpose_mul, transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [he, trace_gram, trace_gram, trace_gram, sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [Matrix.mul_apply, mul_comm (∑ i, (U i j)^2)]
  exact sum_mul_sq_le_sq_mul_sq univ (fun i => V i k) (fun i => U i j)

theorem trace_controls_vector (U : Matrix I J ℝ) (x : J → ℝ) :
    (U *ᵥ x) ⬝ᵥ (U *ᵥ x) ≤ trace (U * Uᵀ) * (x ⬝ᵥ x) := by
  rw [trace_gram, sum_comm, sum_mul]
  refine sum_le_sum fun i _ => ?_
  simpa only [mulVec, dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ (U i) x

namespace Gram

variable {A B : Matrix I I ℝ}

omit [Fintype I] in
theorem symmetric (h : Gram A) : Aᵀ = A := by
  obtain ⟨_,_,U,rfl⟩ := h
  rw [transpose_mul, transpose_transpose]

theorem trace_nonneg (h : Gram A) : 0 ≤ trace A := by
  obtain ⟨_,_,U,rfl⟩ := h
  rw [trace_gram]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem trace_pair (h : Gram A) (k : Gram B) : trace (A * B) ≤ trace A * trace B := by
  obtain ⟨_,_,U,rfl⟩ := h
  obtain ⟨_,_,V,rfl⟩ := k
  exact trace_gram_mul U V

variable [DecidableEq I]

theorem pow (h : Gram A) (n : ℕ) : Gram (A ^ n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨I, inferInstance, 1, by simp⟩
  | one => simpa using h
  | more n ih _ =>
    obtain ⟨L,hl,U,hU⟩ := ih
    refine ⟨L, hl, A * U, ?_⟩
    rw [pow_succ, pow_succ', hU, transpose_mul, h.symmetric]
    simp only [Matrix.mul_assoc]

theorem trace_power (h : Gram A) {m : ℕ} (hm : 0 < m) :
    trace (A ^ m) ≤ trace A ^ m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [pow_succ, pow_succ]
    exact ((h.pow n).trace_pair h).trans (mul_le_mul_of_nonneg_right ih h.trace_nonneg)

theorem trace_multiple (h : Gram A) {m : ℕ} (hm : 0 < m) (n : ℕ) :
    trace (A ^ (m*n)) ≤ trace (A ^ n) ^ m := by
  rw [Nat.mul_comm, pow_mul]
  exact (h.pow n).trace_power hm

end Gram

end Quench.Heat
