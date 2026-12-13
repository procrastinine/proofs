module

public import Mbl.Localization.Entanglement.Choi
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Schmidt rank required for approximation

Work in a right singular basis of the approximating matrix. It has no
columns outside a set of size at most its rank. On each remaining column
the target has squared norm at most its largest squared Schmidt coefficient.
This gives the desired bound without assuming a normalized approximant.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate

variable {L R I : Type*} [Fintype L] [Fintype R] [DecidableEq R]

lemma frobSq_unitary (Y : Matrix L R ℂ) {V : Matrix R R ℂ}
    (hv : V ∈ unitary (Matrix R R ℂ)) :
    frobSq (Y * V) = frobSq Y := by
  rw [frobSq_eq', frobSq_eq' Y, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc V, ← star_eq_conjTranspose V, (Unitary.mem_iff.mp hv).2, Matrix.one_mul]

lemma column_bound (Y : Matrix L R ℂ) {V : Matrix R R ℂ}
    (hv : V ∈ unitary (Matrix R R ℂ)) (i : R) :
    ∑ k, ‖(Y*V) k i‖^2 ≤ ‖Y‖^2 := by
  have he : (Y*V)ᴴ * (Y*V) = coords V (Yᴴ * Y) := by
    simp only [coords, star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc]
  rw [gram_column_norm, he, sq, ← l2_opNorm_conjTranspose_mul_self, ← coords_norm hv]
  exact (Complex.re_le_norm _).trans (entry_le_opNorm _ _ _)

/-- A rank bound times the largest squared singular value limits
the squared norm retained by any approximation. -/
theorem rank_error (X Y : Matrix L R ℂ) [DecidableEq L] :
    frobSq Y ≤ frobSq (Y-X) + X.rank * ‖Y‖^2 := by
  classical
  let hg := (posSemidef_conjTranspose_mul_self X).isHermitian
  let V : Matrix R R ℂ := hg.eigenvectorUnitary
  have hv : V ∈ unitary (Matrix R R ℂ) := hg.eigenvectorUnitary.property
  have he : coords V (Xᴴ * X) = realDiag (weights X) := coords_spectral hg
  have hx : (X*V)ᴴ * (X*V) = realDiag (weights X) := by
    rw [← he]
    simp only [coords, star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc]
  let S := univ.filter (fun j => (weights X j : ℂ) ≠ 0)
  have hr : S.card ≤ X.rank := by
    have hr' : (realDiag (weights X)).rank ≤ X.rank := by
      rw [← hx]
      exact (rank_mul_le _ _).trans (min_le_of_right_le
        ((rank_mul_le _ _).trans (min_le_left _ _)))
    rw [realDiag, rank_diagonal] at hr'
    simpa only [S, Fintype.card_subtype] using hr'
  have hc (i : R) : ∑ k, ‖(Y*V) k i‖^2 ≤
      (∑ k, ‖((Y-X)*V) k i‖^2) + if i ∈ S then ‖Y‖^2 else 0 := by
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      exact (column_bound Y hv i).trans (le_add_of_nonneg_left (by positivity))
    · have hz : weights X i = 0 := by simpa [S] using hi
      rw [ite_eq_right hi, add_zero, Matrix.sub_mul]
      simp only [Matrix.sub_apply, gram_zero hx hz, sub_zero]
      exact le_rfl
  have h := sum_le_sum (s := univ) (fun i _ => hc i)
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    nsmul_eq_mul] at h
  have hs (A : Matrix L R ℂ) : ∑ j, ∑ k, ‖(A*V) k j‖^2 = frobSq A := by
    rw [sum_comm]
    exact frobSq_unitary A hv
  rw [hs, hs] at h
  exact h.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (sq_nonneg _)))

variable [Fintype I]

omit [DecidableEq R] in
/-- Each product operator gives one outer product after Choi vectorization. -/
theorem choi_product_rank (A : I → Matrix L L ℂ) (B : I → Matrix R R ℂ) :
    (choi (∑ i, A i ⊗ₖ B i)).rank ≤ Fintype.card I := by
  let C : Matrix (L × L) I ℂ := Matrix.of fun a i =>
    ((√(Fintype.card (L × R) : ℝ))⁻¹ : ℂ) * A i a.1 a.2
  let D : Matrix I (R × R) ℂ := Matrix.of fun i b => B i b.1 b.2
  have he : choi (∑ i, A i ⊗ₖ B i) = C * D := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [choi_apply, Matrix.sum_apply, kronecker_apply, Finset.mul_sum, Matrix.mul_apply,
      C, D, of_apply, mul_assoc]
  rw [he]
  exact (rank_mul_le _ _).trans (min_le_of_left_le (rank_le_card_width _))

/-- An exact dimension-free lower bound on the number of product operators
needed at a given normalized Hilbert-Schmidt error. -/
theorem choi_rank [DecidableEq L] [Nonempty L] [Nonempty R] {U : Matrix (L × R) (L × R) ℂ}
    (hu : U ∈ unitary (Matrix (L × R) (L × R) ℂ))
    (A : I → Matrix L L ℂ) (B : I → Matrix R R ℂ) :
    1 - hsSq (U - ∑ i, A i ⊗ₖ B i) ≤ (Fintype.card I : ℝ) * ‖choi U‖^2 := by
  have h := rank_error (choi (∑ i, A i ⊗ₖ B i)) (choi U)
  rw [choi_unit hu, choi_distance, add_comm, ← sub_le_iff_le_add] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (choi_product_rank A B))
    (sq_nonneg _))

end Mbl.Localization.Entanglement
