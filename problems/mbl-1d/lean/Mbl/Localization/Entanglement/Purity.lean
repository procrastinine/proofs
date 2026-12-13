module

public import Mbl.Localization.Entanglement.ChoiVariance
public import Mbl.LateTime.Frobenius

/-!
# Reduced purities and operator norms

For a rectangular coefficient matrix the two reduced matrices have
equal squared Hilbert-Schmidt norm. For a collection of coefficients
the same norm of the reduced diagonal ensemble can be written as a
sum of squares of transition matrices.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate


variable {I L R : Type*} [Fintype L] [Fintype R]

/-- Purity of either reduction, without imposing normalization. -/
def purity (X : Matrix L R ℂ) : ℝ := frobSq (Xᴴ * X)

lemma purity_left (X : Matrix L R ℂ) : purity X = frobSq (X * Xᴴ) := by
  rw [purity, frobSq_eq, frobSq_eq, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm Xᴴ]
  simp only [Matrix.mul_assoc]

lemma purity_nonneg (X : Matrix L R ℂ) : 0 ≤ purity X := frobSq_nonneg _

lemma op_fourth_le_purity [DecidableEq R] [Nonempty R] (X : Matrix L R ℂ) :
    ‖X‖^4 ≤ purity X := by
  have h := opNorm_le_frob (Xᴴ * X)
  rw [l2_opNorm_conjTranspose_mul_self, ← sq, ← pow_mul] at h
  exact h

lemma frobSq_adjoint (X : Matrix L R ℂ) : frobSq Xᴴ = frobSq X := by
  rw [frobSq_eq, frobSq_eq', conjTranspose_conjTranspose]

lemma frobSq_mul (X Y : Matrix L R ℂ) : frobSq (Xᴴ * Y) ≤ frobSq X * frobSq Y := by
  have he (i j : R) : ‖(Xᴴ * Y) i j‖^2 ≤
      (∑ k, ‖X k i‖^2) * (∑ k, ‖Y k j‖^2) := by
    have h := Probability.Packet.dot_bound (X.col i) (Y.col j)
    have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow, Probability.Packet.size_sq, Probability.Packet.size_sq] at hh
    exact hh
  rw [frobSq, frobSq, frobSq, sum_comm (f := fun i j => ‖X i j‖^2),
    sum_comm (f := fun i j => ‖Y i j‖^2), sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun j _ => he i j

lemma purity_le_mass (X : Matrix L R ℂ) : purity X ≤ frobSq X ^ 2 := by
  rw [sq]
  exact frobSq_mul X X

variable [Fintype I]

/-- Left reduction of a diagonal ensemble. -/
def leftDensity (X : I → Matrix L R ℂ) := ∑ i, X i * (X i)ᴴ

/-- Transpose of the right reduction of a diagonal ensemble. -/
def rightDensity (X : I → Matrix L R ℂ) := ∑ i, (X i)ᴴ * X i

omit [Fintype R] in
lemma density_adjoint (X : I → Matrix L R ℂ) :
    leftDensity (fun i => (X i)ᴴ) = rightDensity X := by
  simp only [leftDensity, rightDensity, conjTranspose_conjTranspose]

lemma density_purity (X : I → Matrix L R ℂ) :
    frobSq (leftDensity X) = ∑ i, ∑ j, frobSq ((X i)ᴴ * X j) := by
  rw [frobSq_eq, leftDensity, conjTranspose_sum]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sum_mul,
    Matrix.mul_sum, trace_sum, Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [frobSq_eq, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (X j)]
  simp only [Matrix.mul_assoc]

lemma left_purity_le [DecidableEq L] (X : I → Matrix L R ℂ) {V : ℝ}
    (hv : leftDensity X ≤ V • (1 : Matrix L L ℂ)) :
    frobSq (leftDensity X) ≤ V * ∑ i, frobSq (X i) := by
  let A := leftDensity X
  have ht (i) : (trace (A * (X i * (X i)ᴴ))).re ≤ V * frobSq (X i) := by
    have h := (Complex.nonneg_iff.mp
      (((Matrix.le_iff.mp hv).conjTranspose_mul_mul_same (X i)).trace_nonneg)).1
    rw [trace_mul_cycle, trace_mul_comm, sub_mul, smul_mul_assoc, one_mul, trace_sub,
      trace_smul, Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, ← frobSq_eq'] at h
    exact sub_nonneg.mp h
  have hsum := sum_le_sum (s := univ) (fun i _ => ht i)
  rw [← Complex.re_sum, ← trace_sum, ← Matrix.mul_sum, ← Finset.mul_sum] at hsum
  have ha : Aᴴ = A := by
    simp only [A, leftDensity, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [frobSq_eq, ha]
  exact hsum

lemma right_purity_le [DecidableEq R] (X : I → Matrix L R ℂ) {V : ℝ}
    (hv : rightDensity X ≤ V • (1 : Matrix R R ℂ)) :
    frobSq (rightDensity X) ≤ V * ∑ i, frobSq (X i) := by
  simpa only [density_adjoint, frobSq_adjoint] using
    left_purity_le (fun i => (X i)ᴴ) (by rw [density_adjoint]; exact hv)

end Mbl.Localization.Entanglement
