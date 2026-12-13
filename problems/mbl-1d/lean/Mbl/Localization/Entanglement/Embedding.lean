module

public import Mbl.Localization.Entanglement.Purity

/-!
# Isometric inclusion of coefficient matrices

Additional degrees of freedom on either side can be included by
isometries. This covers changes of basis and passive copies, also
when comparing different finite volumes.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate


variable {A B L R : Type*} [Fintype A] [Fintype B] [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R] [DecidableEq B]
    {V : Matrix A L ℂ} {W : Matrix B R ℂ}

/-- Include the left state space by V and the right one by the complex
conjugate of W, so the coefficient matrix transforms by V X W*. -/
def embed (V : Matrix A L ℂ) (W : Matrix B R ℂ) (X : Matrix L R ℂ) :=
  V * X * Wᴴ

lemma norm_left_iso (hv : Vᴴ * V = 1) (X : Matrix L R ℂ) :
    ‖V * X‖ = ‖X‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq, sq, ← l2_opNorm_conjTranspose_mul_self,
    ← l2_opNorm_conjTranspose_mul_self, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Vᴴ, hv, Matrix.one_mul]

theorem norm_embed (hv : Vᴴ * V = 1) (hw : Wᴴ * W = 1) (X : Matrix L R ℂ) :
    ‖embed V W X‖ = ‖X‖ := by
  rw [embed, Matrix.mul_assoc, norm_left_iso hv, ← l2_opNorm_conjTranspose,
    conjTranspose_mul, conjTranspose_conjTranspose, norm_left_iso hw, l2_opNorm_conjTranspose]

omit [DecidableEq B] in
theorem frobSq_embed (hv : Vᴴ * V = 1) (hw : Wᴴ * W = 1) (X : Matrix L R ℂ) :
    frobSq (embed V W X) = frobSq X := by
  rw [embed, frobSq_eq', conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hw, Matrix.one_mul, ← frobSq_eq',
    frobSq_eq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hv,
    Matrix.one_mul, ← frobSq_eq]

/-- The largest Schmidt coefficient is stable in vector norm, uniformly
in the dimensions of both the smaller and the larger spaces. -/
theorem norm_distance [Nonempty B] (hv : Vᴴ * V = 1) (hw : Wᴴ * W = 1)
    (X : Matrix L R ℂ) (Y : Matrix A B ℂ) {ε : ℝ} (he : 0 ≤ ε)
    (h : frobSq (Y - embed V W X) ≤ ε^2) : |‖Y‖ - ‖X‖| ≤ ε := by
  rw [← norm_embed hv hw X]
  exact (abs_norm_sub_norm_le _ _).trans (le_of_sq_le_sq ((opNorm_le_frob _).trans h) he)

omit [DecidableEq L] in
lemma schmidt_le_norm (X : Matrix L R ℂ) (i : R) : schmidt X i ≤ ‖X‖ :=
  le_of_sq_le_sq ((schmidt_sq X i).le.trans (weights_le X i)) (norm_nonneg _)

omit [DecidableEq L] in
lemma mass_le_norm_times_sum (X : Matrix L R ℂ) :
    frobSq X ≤ ‖X‖ * schmidtSum X := by
  rw [frobSq_eq, ← weights_total, schmidtSum, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← schmidt_sq, sq]
  exact mul_le_mul_of_nonneg_right (schmidt_le_norm X i) (schmidt_nonneg X i)

end Mbl.Localization.Entanglement
