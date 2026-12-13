module

public import Mbl.Localization.Entanglement.ChoiReduction

/-!
# Rectangular matrix variance of the Choi ensemble

The reduced density matrices of the ensemble of vectorized spectral
projections are bounded by inverses of the dimensions of the original
subsystems. This estimate holds for every eigenbasis and every bipartition.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate

variable {L R I : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
  {U : Matrix (L × R) (L × R) ℂ}

lemma real_scale {K : Type*} (c : ℝ) (X : Matrix K K ℂ) : (c : ℂ) • X = c • X := by
  ext i j
  simp [Complex.real_smul]

lemma slice_left (hu : U ∈ unitary (Matrix (L × R) (L × R) ℂ)) (a : L × R) :
    slice U a * (slice U a)ᴴ ≤ (Fintype.card (L × R) : ℝ)⁻¹ •
      ((column U a * (column U a)ᴴ) ⊗ₖ (1 : Matrix L L ℂ)) := by
  rw [slice_kronecker, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv,
    ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Complex.ofReal_inv,
    real_scale, conjTranspose_kronecker, ← mul_kronecker_mul]
  exact smul_le_smul_of_nonneg_left
    (kron_le_one (posSemidef_self_mul_conjTranspose _)
      (gram_le_one' _ (conjugate_column hu a))) (by positivity)

lemma slice_right (hu : U ∈ unitary (Matrix (L × R) (L × R) ℂ)) (a : L × R) :
    (slice U a)ᴴ * slice U a ≤ (Fintype.card (L × R) : ℝ)⁻¹ •
      (((column U a)ᴴ * column U a) ⊗ₖ (1 : Matrix R R ℂ)) := by
  rw [slice_kronecker, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv,
    ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Complex.ofReal_inv,
    real_scale, conjTranspose_kronecker, ← mul_kronecker_mul]
  exact smul_le_smul_of_nonneg_left
    (kron_le_one (posSemidef_conjTranspose_mul_self _)
      (gram_le_one _ (conjugate_column hu a))) (by positivity)

omit [Fintype L] in
lemma sum_grams [Fintype I] {X : I → Matrix L L ℂ} {Y : I → Matrix (L × L) (L × L) ℂ}
    {D d : ℝ} (hx : ∑ i, X i = d • (1 : Matrix L L ℂ))
    (hy : ∀ i, Y i ≤ D • (X i ⊗ₖ (1 : Matrix L L ℂ))) :
    ∑ i, Y i ≤ (D*d) • (1 : Matrix (L × L) (L × L) ℂ) := by
  refine (sum_le_sum (fun i _ => hy i)).trans_eq ?_
  have he : ∑ i, (X i ⊗ₖ (1 : Matrix L L ℂ)) = (∑ i, X i) ⊗ₖ (1 : Matrix L L ℂ) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [Matrix.sum_apply, kronecker_apply, Finset.sum_mul]
  rw [← Finset.smul_sum, he, hx, smul_kronecker, one_kronecker_one, smul_smul]

variable [Nonempty L] [Nonempty R]

/-- Left reduced density matrix of the diagonal ensemble. -/
theorem choi_left (hu : U ∈ unitary (Matrix (L × R) (L × R) ℂ)) :
    ∑ a, slice U a * (slice U a)ᴴ ≤ (Fintype.card L : ℝ)⁻¹ •
      (1 : Matrix (L × L) (L × L) ℂ) := by
  have he : (Fintype.card (L × R) : ℝ)⁻¹ * Fintype.card R = (Fintype.card L : ℝ)⁻¹ := by
    rw [Fintype.card_prod, Nat.cast_mul]
    field_simp
  rw [← he]
  exact sum_grams (columns_left hu) (slice_left hu)

/-- Right reduced density matrix of the diagonal ensemble. -/
theorem choi_right (hu : U ∈ unitary (Matrix (L × R) (L × R) ℂ)) :
    ∑ a, (slice U a)ᴴ * slice U a ≤ (Fintype.card R : ℝ)⁻¹ •
      (1 : Matrix (R × R) (R × R) ℂ) := by
  have he : (Fintype.card (L × R) : ℝ)⁻¹ * Fintype.card L = (Fintype.card R : ℝ)⁻¹ := by
    rw [Fintype.card_prod, Nat.cast_mul]
    field_simp
  rw [← he]
  exact sum_grams (columns_right hu) (slice_right hu)

/-- A subfamily of spectral projections satisfies the same variance bounds.
This permits deleting an arbitrary set of dependent phases. -/
theorem choi_variance (hu : U ∈ unitary (Matrix (L × R) (L × R) ℂ)) [Fintype I]
    (p : I ↪ L × R) :
    (∑ i, slice U (p i) * (slice U (p i))ᴴ ≤ (Fintype.card L : ℝ)⁻¹ •
      (1 : Matrix (L × L) (L × L) ℂ)) ∧
    (∑ i, (slice U (p i))ᴴ * slice U (p i) ≤ (Fintype.card R : ℝ)⁻¹ •
      (1 : Matrix (R × R) (R × R) ℂ)) := by
  constructor
  · apply le_trans _ (choi_left hu)
    rw [← sum_map (f := fun a => slice U a * (slice U a)ᴴ)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun a _ _ => (posSemidef_self_mul_conjTranspose _).nonneg)
  · apply le_trans _ (choi_right hu)
    rw [← sum_map (f := fun a => (slice U a)ᴴ * slice U a)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun a _ _ => (posSemidef_conjTranspose_mul_self _).nonneg)

end Mbl.Localization.Entanglement
