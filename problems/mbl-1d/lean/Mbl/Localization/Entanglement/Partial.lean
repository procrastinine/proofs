module

public import Mbl.Localization.Entanglement.Purity

/-!
# Partial traces in Hilbert-Schmidt norm

Tracing out a factor of dimension m increases the squared
Hilbert-Schmidt norm by at most m. The estimate applies to arbitrary
operators and needs no positivity hypothesis.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate


variable {L R : Type*} [Fintype L] [Fintype R]

/-- Trace out the right factor. -/
def reduceLeft (A : Matrix (L × R) (L × R) ℂ) : Matrix L L ℂ :=
  Matrix.of fun i j => ∑ k, A (i,k) (j,k)

/-- Trace out the left factor. -/
def reduceRight (A : Matrix (L × R) (L × R) ℂ) : Matrix R R ℂ :=
  Matrix.of fun i j => ∑ k, A (k,i) (k,j)

lemma norm_sum_le_card (z : R → ℂ) :
    ‖∑ k, z k‖^2 ≤ (Fintype.card R:ℝ) * ∑ k, ‖z k‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun k => ‖z k‖)

theorem reduceLeft_bound (A : Matrix (L × R) (L × R) ℂ) :
    frobSq (reduceLeft A) ≤ Fintype.card R * frobSq A := by
  unfold frobSq
  simp only [reduceLeft, of_apply, Fintype.sum_prod_type, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm (f := fun k j => ∑ l, (Fintype.card R:ℝ) * ‖A (i,k) (j,l)‖^2)]
  refine sum_le_sum fun j _ => (norm_sum_le_card _).trans ?_
  rw [Finset.mul_sum]
  exact sum_le_sum fun k _ =>
    single_le_sum (f := fun l => (Fintype.card R:ℝ) * ‖A (i,k) (j,l)‖^2)
      (fun _ _ => by positivity) (mem_univ k)

lemma frobSq_swap (A : Matrix (L × R) (L × R) ℂ) :
    frobSq (reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) A) = frobSq A := by
  unfold frobSq
  simp only [reindex_apply, submatrix_apply]
  let e := Equiv.prodComm R L
  exact (e.sum_comp (fun i => ∑ j, ‖A i (e j)‖^2)).trans
    (sum_congr rfl fun i _ => e.sum_comp (fun j => ‖A i j‖^2))

theorem reduceRight_bound (A : Matrix (L × R) (L × R) ℂ) :
    frobSq (reduceRight A) ≤ Fintype.card L * frobSq A := by
  exact (reduceLeft_bound (reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) A)).trans_eq
    (congrArg ((Fintype.card L:ℝ) * ·) (frobSq_swap A))

lemma frobSq_transpose (A : Matrix L R ℂ) :
    frobSq Aᵀ = frobSq A := by
  simp only [frobSq, transpose_apply]
  exact sum_comm

end Mbl.Localization.Entanglement
