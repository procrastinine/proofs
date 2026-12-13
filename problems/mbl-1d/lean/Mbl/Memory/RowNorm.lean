module

public import Mbl.Memory.Bounds

/-!
# Absolute row estimates for sums and products

An interaction may act on many sites. A convenient strength for such a
matrix is the maximum absolute row sum, which is submultiplicative. We
compare it to the operator norm only after the local estimates are made.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ} {r s : ℝ}

theorem Rows.sub (ha : Rows A r) (hb : Rows B s) : Rows (A - B) (r + s) := by
  intro i
  calc
    _ ≤ ∑ j, (‖A i j‖ + ‖B i j‖) := Finset.sum_le_sum fun _ _ => norm_sub_le _ _
    _ ≤ r + s := by rw [Finset.sum_add_distrib]; exact add_le_add (ha i) (hb i)

theorem Rows.mul (ha : Rows A r) (hb : Rows B s) (hs : 0 ≤ s) :
    Rows (A * B) (r * s) := by
  intro i
  calc
    _ ≤ ∑ j, ∑ k, ‖A i k‖ * ‖B k j‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Matrix.mul_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => norm_mul_le _ _)
    _ ≤ ∑ k, ‖A i k‖ * s := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hb k) (norm_nonneg _)
    _ ≤ r * s := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (ha i) hs

theorem rows_sum {L : Type*} {F : L → Matrix ι ι ℂ} {f : L → ℝ} (u : Finset L)
    (h : ∀ l ∈ u, Rows (F l) (f l)) : Rows (∑ l ∈ u, F l) (∑ l ∈ u, f l) := by
  intro i
  calc
    _ ≤ ∑ j, ∑ l ∈ u, ‖F l i j‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Matrix.sum_apply]
      exact norm_sum_le _ _
    _ ≤ _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun l hl => h l hl i

variable [Nonempty ι]

/-- Maximum absolute row sum. -/
def rowNorm (A : Matrix ι ι ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => ∑ j, ‖A i j‖

theorem rows_rowNorm (A : Matrix ι ι ℂ) : Rows A (rowNorm A) :=
  fun i => Finset.le_sup' (fun x => ∑ j, ‖A x j‖) (Finset.mem_univ i)

theorem rowNorm_nonneg (A : Matrix ι ι ℂ) : 0 ≤ rowNorm A := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (rows_rowNorm A i)

theorem Rows.rowNorm_le (h : Rows A r) : rowNorm A ≤ r :=
  Finset.sup'_le _ _ fun i _ => h i

theorem rowNorm_mul_le (A B : Matrix ι ι ℂ) :
    rowNorm (A * B) ≤ rowNorm A * rowNorm B :=
  ((rows_rowNorm A).mul (rows_rowNorm B) (rowNorm_nonneg B)).rowNorm_le

variable [DecidableEq ι]

omit [Nonempty ι] in
/-- For a diagonal matrix the row bound is attained in operator norm. -/
theorem rows_diagonal_of_contraction {d : ι → ℝ} (h : ‖realDiag d‖ ≤ 1) :
    Rows (realDiag d) 1 := by
  intro i
  have hd := (entry_le_opNorm _ i i).trans h
  simpa [realDiag, Matrix.diagonal_apply, apply_ite norm] using hd

end Mbl.Memory
