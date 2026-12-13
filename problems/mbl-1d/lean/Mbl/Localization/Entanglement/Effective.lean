module

public import Mbl.Localization.Entanglement.Partial
public import Mbl.Localization.Entanglement.SpectralCut
public import Mbl.Localization.Entanglement.Approximation

/-!
# Effective dimension and the two reduced diagonal ensembles

For an arbitrary vector of initial amplitudes the sum of the reduced
purities is bounded by the inverse effective dimension times the sum
of the two subsystem dimensions. For the propagator a different
estimate gives the sum of the inverse subsystem dimensions.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate


variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    {U : Matrix (L × R) (L × R) ℂ}

/-- Inverse effective dimension in the energy eigenbasis. -/
def collision {I : Type*} [Fintype I] (z : I → ℂ) : ℝ := ∑ a, ‖z a‖^4

/-- Contribution of one eigenvector with its initial amplitude. -/
def components (U : Matrix (L × R) (L × R) ℂ) (z : L × R → ℂ) (a : L × R) :=
  z a • column U a

/-- The full density matrix after dephasing in the given basis. -/
def ensemble (U : Matrix (L × R) (L × R) ℂ) (z : L × R → ℂ) :=
  U * diagonal (fun a => (‖z a‖^2 : ℝ) : L × R → ℂ) * Uᴴ

theorem ensemble_purity (hu : U ∈ unitary (Matrix (L × R) (L × R) ℂ))
    (z : L × R → ℂ) : frobSq (ensemble U z) = collision z := by
  rw [ensemble, ← star_eq_conjTranspose, frobSq_unitary _ (Unitary.star_mem hu),
    ← frobSq_adjoint, conjTranspose_mul, ← star_eq_conjTranspose U,
    frobSq_unitary _ (Unitary.star_mem hu), frobSq_adjoint, frobSq, collision]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      ← pow_mul]
  · intro j _ hj
    simp [diagonal_apply_ne _ (Ne.symm hj)]

lemma ensemble_entry (U : Matrix (L × R) (L × R) ℂ) (z : L × R → ℂ)
    (i j : L × R) :
    ensemble U z i j = ∑ a, (z a * U i a) * star (z a * U j a) := by
  rw [ensemble, Matrix.mul_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_diagonal, conjTranspose_apply, star_mul, Complex.star_def,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  ring

theorem left_ensemble (U : Matrix (L × R) (L × R) ℂ) (z : L × R → ℂ) :
    leftDensity (components U z) = reduceLeft (ensemble U z) := by
  ext i j
  simp only [reduceLeft, of_apply, ensemble_entry, leftDensity, Matrix.sum_apply,
    Matrix.mul_apply, conjTranspose_apply, components, column, Matrix.smul_apply, smul_eq_mul]
  exact sum_comm

theorem right_ensemble (U : Matrix (L × R) (L × R) ℂ) (z : L × R → ℂ) :
    rightDensity (components U z) = (reduceRight (ensemble U z))ᵀ := by
  ext i j
  simp only [reduceRight, of_apply, ensemble_entry, rightDensity, Matrix.sum_apply,
    Matrix.mul_apply, conjTranspose_apply, components, column, Matrix.smul_apply, smul_eq_mul,
    transpose_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

/-- The bound applies to all eigenbases and all inputs, with no
randomness or product-state assumption. -/
theorem effective_dimension (hu : U ∈ unitary (Matrix (L × R) (L × R) ℂ))
    (z : L × R → ℂ) :
    frobSq (rightDensity (components U z)) + frobSq (leftDensity (components U z)) ≤
      ((Fintype.card L : ℝ) + Fintype.card R) * collision z := by
  rw [right_ensemble, left_ensemble, frobSq_transpose, add_mul, ← ensemble_purity hu]
  exact add_le_add (reduceRight_bound _) (reduceLeft_bound _)

variable [Nonempty L] [Nonempty R]

lemma slice_total (hu : U ∈ unitary (Matrix (L × R) (L × R) ℂ)) :
    ∑ i, frobSq (slice U i) = 1 := by
  simp only [slice_weight hu, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- Purity of the Choi diagonal ensemble on both sides together. -/
theorem choi_purities (hu : U ∈ unitary (Matrix (L × R) (L × R) ℂ)) :
    frobSq (rightDensity (slice U)) + frobSq (leftDensity (slice U)) ≤
      (Fintype.card L:ℝ)⁻¹ + (Fintype.card R:ℝ)⁻¹ := by
  refine (add_le_add (right_purity_le _ (choi_right hu))
    (left_purity_le _ (choi_left hu))).trans_eq ?_
  rw [slice_total hu, mul_one, mul_one, add_comm]

end Mbl.Localization.Entanglement
