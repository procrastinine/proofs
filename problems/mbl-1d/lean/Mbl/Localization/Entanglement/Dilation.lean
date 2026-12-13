module

public import Mbl.Localization.Entanglement.ChoiReduction

/-!
# Hermitian dilation of a coefficient matrix

Place a rectangular matrix and its adjoint in the off-diagonal blocks.
The square is block diagonal with the two Gram matrices as blocks.
Consequently a bound on both rectangular variances supplies exactly the
variance needed for the Hermitian trace recursion.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate

namespace Moment

variable {L R I : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

/-- The self-adjoint dilation depends real-linearly on the original matrix. -/
def dilation : Matrix L R ℂ →L[ℝ] Matrix (L ⊕ R) (L ⊕ R) ℂ :=
  LinearMap.toContinuousLinearMap
    (⟨⟨fun X => fromBlocks 0 X Xᴴ 0,
      by intro X Y; simp [fromBlocks_add]⟩,
      by intro c X; simp [fromBlocks_smul]⟩ : Matrix L R ℂ →ₗ[ℝ] _)

omit [DecidableEq L] [DecidableEq R] in
lemma dilation_apply (X : Matrix L R ℂ) : dilation X = fromBlocks 0 X Xᴴ 0 := rfl

omit [DecidableEq L] [DecidableEq R] in
lemma dilation_hermitian (X : Matrix L R ℂ) : (dilation X).IsHermitian := by
  rw [Matrix.IsHermitian, dilation_apply, fromBlocks_conjTranspose]
  simp

lemma dilation_sq (X : Matrix L R ℂ) :
    dilation X ^ 2 = fromBlocks (X * Xᴴ) 0 0 (Xᴴ * X) := by
  rw [dilation_apply, sq, fromBlocks_multiply]
  simp

lemma block_nonneg {A : Matrix L L ℂ} {D : Matrix R R ℂ}
    (ha : 0 ≤ A) (hd : 0 ≤ D) : 0 ≤ fromBlocks A 0 0 D := by
  obtain ⟨X, hx⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  obtain ⟨Y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hd
  refine CStarAlgebra.nonneg_iff_eq_star_mul_self.mpr ⟨fromBlocks X 0 0 Y, ?_⟩
  simp [star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply, hx, hy]

/-- The larger Hermitian operator dominates the rectangular operator norm. -/
theorem dilation_norm (X : Matrix L R ℂ) : ‖X‖ ≤ ‖dilation X‖ := by
  have h : (dilation X)ᴴ * dilation X ≤ ‖dilation X‖^2 •
      (1 : Matrix (L ⊕ R) (L ⊕ R) ℂ) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← CStarAlgebra.norm_le_iff_le_algebraMap _
      (sq_nonneg _) (posSemidef_conjTranspose_mul_self _).nonneg,
      l2_opNorm_conjTranspose_mul_self, sq]
  rw [(dilation_hermitian _).eq, ← sq, dilation_sq] at h
  have he : Xᴴ * X ≤ ‖dilation X‖^2 • (1 : Matrix R R ℂ) := by
    have hu := (Matrix.le_iff.mp h).submatrix (Sum.inr : R → L ⊕ R)
    simp only [Matrix.submatrix_sub, Matrix.submatrix_smul, Pi.sub_apply, Pi.smul_apply,
      submatrix_one _ Sum.inr_injective] at hu
    exact Matrix.le_iff.mpr hu
  rw [← Algebra.algebraMap_eq_smul_one, ← CStarAlgebra.norm_le_iff_le_algebraMap _
    (sq_nonneg _) (posSemidef_conjTranspose_mul_self _).nonneg,
    l2_opNorm_conjTranspose_mul_self, ← sq] at he
  exact le_of_sq_le_sq he (norm_nonneg _)

lemma rotated_sq (X : Matrix L R ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    dilation (z • X) ^ 2 = fromBlocks (X * Xᴴ) 0 0 (Xᴴ * X) := by
  rw [dilation_sq, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_comm (star z) z,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  simp

variable [Fintype I]

theorem dilation_variance (X : I → Matrix L R ℂ) {V : ℝ}
    (hl : ∑ i, X i * (X i)ᴴ ≤ V • (1 : Matrix L L ℂ))
    (hr : ∑ i, (X i)ᴴ * X i ≤ V • (1 : Matrix R R ℂ))
    (z : I → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    ∑ i, dilation (z i • X i) ^ 2 ≤ V • (1 : Matrix (L ⊕ R) (L ⊕ R) ℂ) := by
  have he : (∑ i, dilation (z i • X i) ^ 2) =
      fromBlocks (∑ i, X i * (X i)ᴴ) 0 0 (∑ i, (X i)ᴴ * X i) := by
    simp_rw [fun i => rotated_sq (X i) (hz i)]
    ext (a | a) (b | b) <;> simp [Matrix.sum_apply]
  rw [he, ← fromBlocks_one (l := L) (m := R), fromBlocks_smul, smul_zero, smul_zero,
    ← sub_nonneg, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero, neg_zero,
    add_zero, add_zero, ← sub_eq_add_neg, ← sub_eq_add_neg]
  exact block_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)

end Moment

end Mbl.Localization.Entanglement
