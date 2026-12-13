module

public import Mbl.Localization.Entanglement.Choi
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Reduced matrices of a vectorized projection

Tracing out either doubled subsystem gives a tensor product of two
reduced matrices of the original state. The second factor is bounded
above by the identity. Upon summing over an orthonormal basis the
first factors add up to a scalar multiple of the identity.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {U : Matrix (L × R) (L × R) ℂ}

omit [DecidableEq L] in
lemma gram_le_one (X : Matrix L R ℂ) (hx : ‖X‖^2 ≤ 1) :
    Xᴴ * X ≤ 1 := by
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _
    (posSemidef_conjTranspose_mul_self X).nonneg, l2_opNorm_conjTranspose_mul_self, ← sq]
  exact hx

lemma gram_le_one' (X : Matrix L R ℂ) (hx : ‖X‖^2 ≤ 1) :
    X * Xᴴ ≤ 1 := by
  simpa only [conjTranspose_conjTranspose] using
    gram_le_one Xᴴ (by rw [l2_opNorm_conjTranspose]; exact hx)

omit [Fintype L] [Fintype R] [DecidableEq L] in
lemma kron_le_one {X : Matrix L L ℂ} {Y : Matrix R R ℂ}
    (hx : X.PosSemidef) (hy : Y ≤ 1) : X ⊗ₖ Y ≤ X ⊗ₖ (1 : Matrix R R ℂ) := by
  rw [Matrix.le_iff] at hy ⊢
  have he : X ⊗ₖ (1 : Matrix R R ℂ) - X ⊗ₖ Y = X ⊗ₖ (1-Y) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    rw [Matrix.sub_apply, kronecker_apply, kronecker_apply, kronecker_apply, Matrix.sub_apply,
      mul_sub]
  rw [he]
  exact hx.kronecker hy

lemma conjugate_column (hu : U ∈ unitary (Matrix (L × R) (L × R) ℂ)) (a : L × R) :
    ‖(column U a).map conj‖^2 ≤ 1 := by
  let : Nonempty R := ⟨a.2⟩
  apply (opNorm_le_frob _).trans
  simpa only [frobSq, Matrix.map_apply, Complex.norm_conj] using (column_unit hu a).le

theorem columns_left (hu : U ∈ unitary (Matrix (L × R) (L × R) ℂ)) :
    ∑ a, column U a * (column U a)ᴴ = (Fintype.card R : ℝ) • (1 : Matrix L L ℂ) := by
  have h (i j : L) (k : R) :
      ∑ a, U (i,k) a * star (U (j,k) a) = if i = j then 1 else 0 := by
    have he := congrArg (fun X : Matrix (L × R) (L × R) ℂ => X (i,k) (j,k))
      (Unitary.mem_iff.mp hu).2
    simpa [Matrix.mul_apply, star_eq_conjTranspose, Matrix.one_apply] using he
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, column, of_apply]
  rw [sum_comm]
  simp only [h]
  simp [Matrix.one_apply, Complex.real_smul]

theorem columns_right (hu : U ∈ unitary (Matrix (L × R) (L × R) ℂ)) :
    ∑ a, (column U a)ᴴ * column U a = (Fintype.card L : ℝ) • (1 : Matrix R R ℂ) := by
  have h (i j : R) (k : L) :
      ∑ a, star (U (k,i) a) * U (k,j) a = if i = j then 1 else 0 := by
    have he := congrArg (fun X : Matrix (L × R) (L × R) ℂ => X (k,j) (k,i))
      (Unitary.mem_iff.mp hu).2
    simpa [Matrix.mul_apply, star_eq_conjTranspose, Matrix.one_apply, eq_comm, mul_comm] using he
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, column, of_apply]
  rw [sum_comm]
  simp only [h]
  simp [Matrix.one_apply, Complex.real_smul]

end Mbl.Localization.Entanglement
