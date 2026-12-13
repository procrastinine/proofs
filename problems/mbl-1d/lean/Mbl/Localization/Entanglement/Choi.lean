module

public import Mbl.Localization.Entanglement.Schmidt
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Choi vectorization across a bipartition

Regroup both copies of the left subsystem and both copies of the
right subsystem. The resulting coefficient matrix has Frobenius
norm equal to the normalized Hilbert-Schmidt norm of the operator.
For a rank-one spectral projection its entries are the products of
the corresponding eigenvector coefficients and their conjugates.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate

variable {L R : Type*} [Fintype L] [Fintype R]

/-- Squared Hilbert-Schmidt norm without dimension normalization. -/
def frobSq (X : Matrix L R ℂ) : ℝ := ∑ i, ∑ j, ‖X i j‖^2

lemma frobSq_nonneg (X : Matrix L R ℂ) : 0 ≤ frobSq X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

lemma frobSq_eq (X : Matrix L R ℂ) : frobSq X = (trace (Xᴴ * X)).re := by
  classical
  exact (weights_norm X).symm.trans (weights_total X)

lemma frobSq_eq' (X : Matrix L R ℂ) : frobSq X = (trace (X * Xᴴ)).re := by
  rw [frobSq_eq, trace_mul_comm]

lemma opNorm_le_frob (X : Matrix L R ℂ) [DecidableEq R] [Nonempty R] :
    ‖X‖^2 ≤ frobSq X := by
  obtain ⟨i, hi⟩ := (largest_weight X).1
  rw [← hi, frobSq_eq, ← weights_total]
  exact single_le_sum (f := weights X) (fun j _ => weights_nonneg X j) (mem_univ i)

lemma frobSq_smul (z : ℂ) (X : Matrix L R ℂ) : frobSq (z • X) = ‖z‖^2 * frobSq X := by
  simp only [frobSq, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

/-- Choi vector, in coefficient matrix form, normalized by the square
root of the dimension of the original Hilbert space. -/
def choi : Matrix (L × R) (L × R) ℂ →ₗ[ℂ] Matrix (L × L) (R × R) ℂ where
  toFun X := Matrix.of fun i j =>
    ((√(Fintype.card (L × R) : ℝ))⁻¹ : ℂ) * X (i.1,j.1) (i.2,j.2)
  map_add' X Y := by ext; simp [mul_add]
  map_smul' z X := by ext; simp [mul_left_comm]

lemma choi_apply (X : Matrix (L × R) (L × R) ℂ) (i : L × L) (j : R × R) :
    choi X i j = ((√(Fintype.card (L × R) : ℝ))⁻¹ : ℂ) * X (i.1,j.1) (i.2,j.2) := rfl

/-- Vectorization preserves the normalized Hilbert-Schmidt metric exactly. -/
theorem choi_isometry (X : Matrix (L × R) (L × R) ℂ) :
    frobSq (choi X) = hsSq X := by
  rw [frobSq, hsSq_eq_sum, div_eq_inv_mul]
  simp only [choi_apply, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Fintype.sum_prod_type, Finset.mul_sum, Complex.normSq_eq_norm_sq]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem choi_distance (X Y : Matrix (L × R) (L × R) ℂ) :
    frobSq (choi X - choi Y) = hsSq (X-Y) := by rw [← map_sub, choi_isometry]

variable [DecidableEq L] [DecidableEq R] {U : Matrix (L × R) (L × R) ℂ}

theorem choi_unit [Nonempty L] [Nonempty R] (hu : U ∈ unitary (Matrix (L × R) (L × R) ℂ)) :
    frobSq (choi U) = 1 := by
  rw [choi_isometry, hsSq, (Unitary.mem_iff.mp hu).1, trace_one, Complex.natCast_re,
    div_self (by positivity)]

/-- Coefficient matrix of one eigenvector. -/
def column (U : Matrix (L × R) (L × R) ℂ) (a : L × R) : Matrix L R ℂ :=
  Matrix.of fun i j => U (i,j) a

/-- Choi coefficient matrix for the rank-one projector onto column a. -/
def slice (U : Matrix (L × R) (L × R) ℂ) (a : L × R) : Matrix (L × L) (R × R) ℂ :=
  choi (vecMulVec (U.col a) (star (U.col a)))

omit [DecidableEq L] [DecidableEq R] in
lemma slice_kronecker (U : Matrix (L × R) (L × R) ℂ) (a : L × R) :
    slice U a = ((√(Fintype.card (L × R) : ℝ))⁻¹ : ℂ) •
      (column U a ⊗ₖ (column U a).map conj) := by
  ext
  rfl

theorem column_unit (hu : U ∈ unitary (Matrix (L × R) (L × R) ℂ)) (a : L × R) :
    frobSq (column U a) = 1 := by
  have h := gram_column_norm U a
  rw [← star_eq_conjTranspose, (Unitary.mem_iff.mp hu).1, one_apply_eq, Complex.one_re,
    Fintype.sum_prod_type] at h
  exact h

theorem choi_expansion (U : Matrix (L × R) (L × R) ℂ) (z : L × R → ℂ) :
    choi (U * diagonal z * Uᴴ) = ∑ a, z a • slice U a := by
  ext i j
  rw [choi_apply, Matrix.mul_apply]
  simp only [choi_apply, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, slice, vecMulVec_apply, col_apply,
    Pi.star_apply, Finset.mul_sum]
  exact sum_congr rfl fun a _ => by ring

/-- Orthogonality of the vectorized spectral projections, including
the normalization factor in the Choi convention. -/
theorem slice_orthogonal (hu : U ∈ unitary (Matrix (L × R) (L × R) ℂ)) (z : L × R → ℂ) :
    frobSq (∑ a, z a • slice U a) =
      (∑ a, ‖z a‖^2) / (Fintype.card (L × R) : ℝ) := by
  rw [← choi_expansion, choi_isometry, ← star_eq_conjTranspose,
    hsSq_mul_unitary (Unitary.star_mem hu), hsSq_unitary_mul hu, hsSq]
  simp only [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    trace_diagonal, Complex.re_sum, Pi.star_apply, Complex.star_def,
    mul_comm (starRingEnd _ _), Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem slice_weight (hu : U ∈ unitary (Matrix (L × R) (L × R) ℂ)) (a : L × R) :
    frobSq (slice U a) = 1 / (Fintype.card (L × R) : ℝ) := by
  have h : ∑ i, ‖(Pi.single a (1:ℂ) : L × R → ℂ) i‖^2 = 1 := by
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · simp
    · exact fun i _ hi => by simp [hi]
  simpa [Pi.single_apply, ite_smul] using
    (slice_orthogonal hu (Pi.single a 1)).trans (congrArg (· / (Fintype.card (L × R) : ℝ)) h)

end Mbl.Localization.Entanglement
