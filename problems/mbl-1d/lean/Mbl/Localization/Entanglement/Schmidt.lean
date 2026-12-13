module

public import Mbl.Memory.Sign
public import Mathlib.Analysis.Matrix.Order

/-!
# Schmidt coefficients of bipartite pure states

For a state with left and right indices we use its rectangular coefficient
matrix. The squared Schmidt coefficients are the eigenvalues of the
right Gram matrix, including any extra zeros. A singular factorization
with a rectangular contraction avoids padding the sides to equal sizes.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Finset Matrix Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq R]

/-- Eigenvalues of the reduced density matrix, without assuming normalization. -/
def weights (X : Matrix L R ℂ) : R → ℝ :=
  (posSemidef_conjTranspose_mul_self X).isHermitian.eigenvalues

/-- Schmidt coefficients, including any zero modes on the right. -/
def schmidt (X : Matrix L R ℂ) (i : R) : ℝ := √(weights X i)

/-- The trace norm of the coefficient matrix. -/
def schmidtSum (X : Matrix L R ℂ) : ℝ := ∑ i, schmidt X i

lemma weights_nonneg (X : Matrix L R ℂ) (i : R) : 0 ≤ weights X i :=
  (posSemidef_conjTranspose_mul_self X).eigenvalues_nonneg _

lemma schmidt_nonneg (X : Matrix L R ℂ) (i : R) : 0 ≤ schmidt X i :=
  Real.sqrt_nonneg _

lemma schmidt_sq (X : Matrix L R ℂ) (i : R) : schmidt X i ^ 2 = weights X i :=
  Real.sq_sqrt (weights_nonneg _ _)

lemma schmidtSum_nonneg (X : Matrix L R ℂ) : 0 ≤ schmidtSum X :=
  sum_nonneg (fun i _ => schmidt_nonneg X i)

theorem weights_total (X : Matrix L R ℂ) :
    ∑ i, weights X i = (trace (Xᴴ * X)).re := by
  let hg := (posSemidef_conjTranspose_mul_self X).isHermitian
  rw [← coords_trace hg.eigenvectorUnitary.property, coords_spectral hg, realDiag,
    trace_diagonal, Complex.re_sum]
  simp [weights]

theorem weights_norm (X : Matrix L R ℂ) :
    ∑ i, weights X i = ∑ i, ∑ j, ‖X i j‖^2 := by
  rw [weights_total, trace_mul_comm]
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

lemma weights_le (X : Matrix L R ℂ) (i : R) : weights X i ≤ ‖X‖^2 := by
  have hg := (posSemidef_conjTranspose_mul_self X).isHermitian
  have he := entry_le_opNorm (coords hg.eigenvectorUnitary (Xᴴ * X)) i i
  rw [coords_norm hg.eigenvectorUnitary.property, coords_spectral hg, realDiag,
    diagonal_apply_eq, Complex.norm_real, Real.norm_eq_abs,
    l2_opNorm_conjTranspose_mul_self, ← sq] at he
  exact (le_abs_self _).trans he

omit [Fintype R] [DecidableEq R] in
lemma gram_column_norm (Y : Matrix L R ℂ) (j : R) :
    ∑ i, ‖Y i j‖^2 = ((Yᴴ * Y) j j).re := by
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, mul_comm (starRingEnd _ _),
    Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

omit [Fintype R] in
lemma gram_zero {Y : Matrix L R ℂ} {d : R → ℝ} (hg : Yᴴ * Y = realDiag d)
    {j : R} (h : d j = 0) (i : L) : Y i j = 0 := by
  have hs : ∑ k, ‖Y k j‖^2 = 0 := by
    rw [gram_column_norm, hg, realDiag, diagonal_apply_eq, Complex.ofReal_re, h]
  have hi := (single_le_sum (f := fun k => ‖Y k j‖^2) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans_eq hs
  simpa using (le_antisymm hi (sq_nonneg _))

/-- After a change of basis on the right the columns are orthogonal.
Normalize the nonzero columns and leave zero columns unchanged. -/
theorem rectangular_polar (X : Matrix L R ℂ) :
    ∃ V ∈ unitary (Matrix R R ℂ), ∃ W : Matrix L R ℂ, ‖W‖ ≤ 1 ∧
      X * V = W * realDiag (schmidt X) ∧ Wᴴ * (X * V) = realDiag (schmidt X) := by
  let hg := (posSemidef_conjTranspose_mul_self X).isHermitian
  let V : Matrix R R ℂ := hg.eigenvectorUnitary
  have hv : V ∈ unitary (Matrix R R ℂ) := hg.eigenvectorUnitary.property
  let Y := X * V
  have hy : Yᴴ * Y = realDiag (weights X) := by
    have he : coords V (Xᴴ * X) = realDiag (weights X) := coords_spectral hg
    rw [← he, coords, star_eq_conjTranspose]
    simp only [Y, conjTranspose_mul, Matrix.mul_assoc]
  let D := realDiag (fun i => (schmidt X i)⁻¹)
  have hd : Dᴴ = D := (realDiag_hermitian _).eq
  refine ⟨V, hv, Y * D, ?_, ?_, ?_⟩
  · have he : ‖(Y * D)ᴴ * (Y * D)‖ ≤ 1 := by
      rw [conjTranspose_mul, hd, Matrix.mul_assoc, ← Matrix.mul_assoc Yᴴ Y, hy]
      unfold D realDiag
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal, l2_opNorm_diagonal]
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro j
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
        ← schmidt_sq]
      by_cases hj : schmidt X j = 0
      · simp [hj]
      · field_simp
        norm_num
    rw [l2_opNorm_conjTranspose_mul_self] at he
    nlinarith [norm_nonneg (Y * D)]
  · change Y = Y * D * realDiag (schmidt X)
    ext i j
    rw [realDiag, Matrix.mul_diagonal, show D = realDiag _ from rfl, realDiag,
      Matrix.mul_diagonal]
    by_cases hj : schmidt X j = 0
    · rw [gram_zero hy (show weights X j = 0 by rw [← schmidt_sq, hj]; norm_num)]
      simp
    · rw [mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hj, Complex.ofReal_one, mul_one]
  · change (Y * D)ᴴ * Y = _
    rw [conjTranspose_mul, hd, Matrix.mul_assoc, hy]
    unfold D realDiag
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, ← schmidt_sq, sq, ← mul_assoc]
    by_cases hi : schmidt X i = 0
    · simp [hi]
    · rw [inv_mul_cancel₀ hi, one_mul]

/-- The largest squared Schmidt coefficient equals the squared operator norm. -/
theorem largest_weight [Nonempty R] (X : Matrix L R ℂ) :
    IsGreatest (Set.range (weights X)) (‖X‖^2) := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (weights X) univ_nonempty
  have hu : ‖X‖^2 ≤ weights X i := by
    have hg := (posSemidef_conjTranspose_mul_self X).isHermitian
    rw [sq, ← l2_opNorm_conjTranspose_mul_self, ← coords_norm hg.eigenvectorUnitary.property,
      coords_spectral hg, realDiag, l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (weights_nonneg X i)).mpr
    intro j
    change ‖(weights X j : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (weights_nonneg _ _)]
    exact hi _ (mem_univ _)
  exact ⟨⟨i, le_antisymm (weights_le X i) hu⟩, Set.forall_mem_range.mpr (weights_le X)⟩

/-- Min-entropy of a normalized coefficient matrix, with natural logarithms. -/
def minEntropy (X : Matrix L R ℂ) : ℝ := -Real.log (‖X‖^2)

/-- Rényi entropy of order one half. -/
def halfEntropy (X : Matrix L R ℂ) : ℝ := 2 * Real.log (schmidtSum X)

end Mbl.Localization.Entanglement
