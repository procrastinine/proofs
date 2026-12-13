module

public import Mbl.TraceBasis.Weights

/-!
# The rank-one frame of the measurement

Each effect is a sum of rank-one terms with column norms squared
equal to its eigenvalues. Selecting any D different columns, even
from an infinite list, gives a square contraction because their
rank-one terms sum to at most the identity.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory
open scoped ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K] {A : I → Matrix K K ℂ}

/-- Positive rank-one operator associated with a column. -/
def outer (v : K → ℂ) := vecMulVec v (star v)

omit [Fintype K] [DecidableEq K] in
lemma outer_nonneg (v : K → ℂ) : 0 ≤ outer v :=
  (posSemidef_vecMulVec_self_star v).nonneg

omit [DecidableEq K] in
lemma sum_outer (X : Matrix K K ℂ) : ∑ j, outer (X.col j) = X * star X := by
  ext i k
  simp [outer, vecMulVec_apply, Matrix.sum_apply, Matrix.mul_apply, star_eq_conjTranspose]

omit [DecidableEq K] in
lemma outer_overlap (U X : Matrix K K ℂ) (j : K) :
    (coords U (outer (X.col j)) j j).re = Complex.normSq ((star U * X) j j) := by
  have he : star ((star U) *ᵥ X.col j) = star (X.col j) ᵥ* U := by
    rw [star_mulVec, ← star_eq_conjTranspose, star_star]
  rw [coords, outer, mul_vecMulVec, vecMulVec_mul, vecMulVec_apply, ← he,
    Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  rfl

namespace Measurement

variable (h : Measurement A)

/-- Columns of each effect's eigenbasis, scaled by the square roots
of its eigenvalues. -/
def frame (i : I) : Matrix K K ℂ :=
  (h.positive i).isHermitian.eigenvectorUnitary *
    realDiag (fun k => Real.sqrt (h.weight (i,k)))

lemma sqrt_frame (i : I) :
    let D := realDiag (fun k => Real.sqrt (h.weight (i,k)))
    star D = D ∧ D * D = realDiag (fun k => h.weight (i,k)) := by
  dsimp only [realDiag]
  constructor
  · rw [star_diag]
    simp
  · rw [diagonal_mul_diagonal]
    congr 1
    funext k
    rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (h.weight_nonneg _)]

lemma frame_gram (i : I) :
    star (h.frame i) * h.frame i = realDiag (fun k => h.weight (i,k)) := by
  rw [frame, star_mul, (h.sqrt_frame i).1, Matrix.mul_assoc, ← Matrix.mul_assoc
    (star ((h.positive i).isHermitian.eigenvectorUnitary : Matrix K K ℂ)),
    (Unitary.mem_iff.mp (h.positive i).isHermitian.eigenvectorUnitary.property).1, one_mul]
  exact (h.sqrt_frame i).2

lemma frame_total (i : I) :
    ∑ k, outer ((h.frame i).col k) = A i := by
  have ha := (h.positive i).isHermitian
  rw [sum_outer, frame, star_mul, (h.sqrt_frame i).1, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ _ (star (ha.eigenvectorUnitary : Matrix K K ℂ)), (h.sqrt_frame i).2]
  rw [← Matrix.mul_assoc]
  exact (show _ = A i from by
    have he := coords_inv ha.eigenvectorUnitary.property (A i)
    rw [coords_spectral ha, coords, star_star] at he
    exact he)

/-- Assemble a square matrix using the selected D columns. -/
def selected (e : K ↪ I × K) : Matrix K K ℂ :=
  Matrix.of fun i j => h.frame (e j).1 i (e j).2

lemma selected_col (e : K ↪ I × K) (j : K) :
    (h.selected e).col j = (h.frame (e j).1).col (e j).2 := rfl

lemma selected_weight (e : K ↪ I × K) (j : K) :
    ((star (h.selected e) * h.selected e) j j).re = h.weight (e j) := by
  rw [← column_inner, selected_col, column_inner, frame_gram, realDiag,
    diagonal_apply_eq, Complex.ofReal_re]

lemma selected_le (e : K ↪ I × K) (j : K) :
    outer ((h.selected e).col j) ≤ A (e j).1 := by
  rw [selected_col, ← h.frame_total (e j).1]
  exact Finset.single_le_sum (f := fun k => outer ((h.frame (e j).1).col k))
    (fun k _ => outer_nonneg _) (mem_univ (e j).2)

lemma selected_contraction (e : K ↪ I × K) :
    h.selected e * star (h.selected e) ≤ 1 := by
  classical
  let T := univ.image (fun j => (e j).1)
  let f (p : I × K) := outer ((h.frame p.1).col p.2)
  have he : univ.map e ⊆ T ×ˢ univ := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := mem_map.mp hp
    exact mem_product.mpr ⟨mem_image.mpr ⟨j, mem_univ _, rfl⟩, mem_univ _⟩
  rw [← sum_outer]
  change ∑ j, f (e j) ≤ 1
  rw [← Finset.sum_map]
  refine (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => outer_nonneg _)).trans ?_
  rw [Finset.sum_product]
  simp only [h.frame_total]
  exact h.sum_le T

end Measurement

end Mbl.TraceBasis
