module

public import Mbl.Localization.Entanglement.Purity
public import Mbl.Localization.Entanglement.Frequencies

/-!
# A matrix-valued Fourier expansion of the reduced state

The zero mode is exactly the diagonal ensemble. The sum of squared
norms of the other modes equals the purity of the opposite reduction
minus the diagonal contributions. Neither identity depends on the
energy eigenvectors being product vectors.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate


namespace Transition

variable {I L R : Type*} [Fintype I] [Fintype L] [Fintype R]

/-- Fourier coefficients of the reduced density matrix on the right. -/
def coefficient (X : I → Matrix L R ℂ) : Index I → Matrix R R ℂ
  | none => rightDensity X
  | some a => (X a.val.1)ᴴ * X a.val.2

/-- Exact sum of the squared Hilbert-Schmidt norms of all the coefficients.
The diagonal is counted just once. -/
theorem weight_identity (X : I → Matrix L R ℂ) :
    (∑ a, frobSq (coefficient X a)) + ∑ i, purity (X i) =
      frobSq (rightDensity X) + frobSq (leftDensity X) := by
  rw [Fintype.sum_option, density_purity,
    sum_all (fun a => frobSq ((X a.1)ᴴ * X a.2))]
  simp only [coefficient, purity]
  abel

theorem weight_le (X : I → Matrix L R ℂ) :
    (∑ a, frobSq (coefficient X a)) ≤
      frobSq (rightDensity X) + frobSq (leftDensity X) :=
  (le_add_of_nonneg_right (sum_nonneg (fun i _ => purity_nonneg (X i)))).trans_eq
    (weight_identity X)

omit [Fintype R] in
theorem reduced (X : I → Matrix L R ℂ) (E : I → ℝ) (t : ℝ) :
    (Moment.wave X E t)ᴴ * Moment.wave X E t =
      ∑ a, phase (energy E a) t • coefficient X a := by
  rw [Moment.wave, conjTranspose_sum, Matrix.sum_mul, Fintype.sum_option]
  simp only [Matrix.mul_sum, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, star_phase, neg_neg, ← phase_add, neg_add_eq_sub]
  rw [sum_all (fun a => phase (E a.1 - E a.2) t • ((X a.1)ᴴ * X a.2))]
  simp only [energy, coefficient, sub_self, phase_zero, one_smul, rightDensity]

/-- Complex trace before taking the real part. -/
def signal (X : I → Matrix L R ℂ) (E : I → ℝ) (t : ℝ) : ℂ :=
  let A := (Moment.wave X E t)ᴴ * Moment.wave X E t
  trace (A * Aᴴ)

theorem signal_re (X : I → Matrix L R ℂ) (E : I → ℝ) (t : ℝ) :
    (signal X E t).re = purity (Moment.wave X E t) := (frobSq_eq' _).symm

/-- Scalar coefficients of the purity as a function of time. -/
def gram (X : I → Matrix L R ℂ) (a b : Index I) :=
  trace (coefficient X a * (coefficient X b)ᴴ)

theorem signal_expansion (X : I → Matrix L R ℂ) (E : I → ℝ) (t : ℝ) :
    signal X E t = ∑ a, ∑ b, phase (energy E a - energy E b) t * gram X a b := by
  simp only [signal, reduced]
  rw [conjTranspose_sum, Matrix.sum_mul]
  simp only [conjTranspose_smul, star_phase,
    Matrix.mul_sum, trace_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
    smul_eq_mul, ← phase_add, neg_add_eq_sub, gram]

lemma gram_bound (X : I → Matrix L R ℂ) (a b : Index I) :
    ‖gram X a b‖ ≤ (frobSq (coefficient X a) + frobSq (coefficient X b)) / 2 := by
  refine (trace_frobenius (coefficient X a) (coefficient X b)ᴴ).trans ?_
  rw [← star_eq_conjTranspose, frobenius_star, frobSq_eq, frobSq_eq,
    ← star_eq_conjTranspose, ← star_eq_conjTranspose, ← frobenius_trace, ← frobenius_trace]
  nlinarith [sq_nonneg (frobeniusNorm (coefficient X a) - frobeniusNorm (coefficient X b))]

theorem diagonal_sum (X : I → Matrix L R ℂ) {E : I → ℝ} {δ : ℝ}
    (h : PairGap E δ) (hδ : 0 < δ) :
    (∑ a, ∑ b, if energy E a = energy E b then gram X a b else 0).re =
      ∑ a, frobSq (coefficient X a) := by
  classical
  simp only [(injective h hδ).eq_iff, sum_ite_eq, mem_univ, ite_true, Complex.re_sum,
    gram, ← frobSq_eq']

end Transition

end Mbl.Localization.Entanglement
