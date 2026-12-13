module

public import Kpz.Profile.WaveUniformVolume

/-!
# The half moment in a block basis

When the diagonal blocks of the Gram matrix have been diagonalized,
the column lengths are the singular values of the restrictions.
Two applications of Cauchy–Schwarz show that their square roots
dominate those of the full matrix in sum.
-/

@[expose] public section

noncomputable section

open Matrix Real

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {n : ℕ} {A U V : SquareMatrix n}

def colLength (A : SquareMatrix n) (i : Fin n) := √((Aᴴ * A) i i).re

lemma gram_diagonal (A : SquareMatrix n) (j : Fin n) :
    ((Aᴴ * A) j j).re = ∑ i, ‖A i j‖^2 := by
  rw [Matrix.mul_apply,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_apply,Complex.star_def,mul_comm,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

lemma unit_column (hu : Uᴴ * U = 1) (j : Fin n) : ∑ i, ‖U i j‖^2 = 1 := by
  rw [← gram_diagonal,hu,Matrix.one_apply_eq,Complex.one_re]

lemma unit_row (hu : Uᴴ * U = 1) (i : Fin n) : ∑ j, ‖U i j‖^2 = 1 := by
  have ht : Uᴴᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp hu]
  simpa only [conjTranspose_apply,norm_star] using unit_column ht i

private lemma weighted_root (w x : Fin n → ℝ) (hw : ∑ i, w i ^ 2 = 1) :
    ∑ i, w i ^ 2 * x i ≤ √(∑ i, w i ^ 2 * x i ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ w (fun i => w i * x i)
  rw [hw,Real.sqrt_one,one_mul] at h
  simpa only [mul_pow,← mul_assoc,← sq] using h

lemma column_formula (hu : Uᴴ * U = 1) (V : SquareMatrix n) (g : ℕ → ℝ) (j : Fin n) :
    colLength (U * stretches n g * V) j = √(∑ i, ‖V i j‖^2 * exp (g i.val)^2) := by
  rw [colLength,Matrix.mul_assoc,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,
    hu,Matrix.mul_one,gram_diagonal]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [stretches,diagonal_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_pow,mul_comm]

lemma column_compare (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (g : ℕ → ℝ) :
    ∑ i : Fin n, exp (g i.val/2) ≤ ∑ j, √(colLength (U * stretches n g * V) j) := by
  have he (x : ℝ) : exp (x/2)^2 = exp x := by
    rw [sq,← Real.exp_add,add_halves]
  calc
    _ = ∑ i : Fin n, ∑ j, ‖V i j‖^2 * exp (g i.val/2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul,unit_row hv,one_mul]
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j _
      rw [column_formula hu]
      have hh := weighted_root (fun i => ‖V i j‖) (fun i => exp (g i.val/2)) (unit_column hv j)
      simp only [he] at hh
      exact hh.trans (Real.sqrt_le_sqrt
        (weighted_root (fun i => ‖V i j‖) (fun i => exp (g i.val)) (unit_column hv j)))

lemma columns_bound (ha : A.det ≠ 0) (hu : Uᴴ * U = 1) :
    ∑ i : Fin n, exp (logarithms A i.val/2) ≤ ∑ j, √(colLength (A * U) j) := by
  obtain ⟨L,M,hL,hM,he⟩ := (canonical ha).factors
  have hv := product_isometry hM hu
  conv_rhs => rw [he,Matrix.mul_assoc]
  exact column_compare hL hv _

lemma stretches_adjoint (n : ℕ) (g : ℕ → ℝ) :
    (stretches n g)ᴴ = stretches n g := by
  rw [stretches,diagonal_conjTranspose]
  congr 1
  funext j
  rw [Pi.star_apply, Complex.star_def,Complex.conj_ofReal]

lemma inverse_adjoint_factors {L M : SquareMatrix n} (ha : A.det ≠ 0)
    (hL : Lᴴ * L = 1) (hM : Mᴴ * M = 1) (he : A = L * stretches n (logarithms A) * M) :
    A⁻¹ᴴ = L * stretches n (fun i => -logarithms A i) * M := by
  have hh := reciprocal_stretches n (logarithms A)
  have h₁ : A⁻¹ᴴ * Aᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul,Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr ha),
      Matrix.conjTranspose_one]
  refine left_inv_eq_right_inv h₁ ?_
  conv_lhs => lhs; rw [he]
  rw [conjTranspose_mul,conjTranspose_mul,stretches_adjoint]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ Lᴴ L,hL,Matrix.mul_one,Matrix.mul_assoc Mᴴ (stretches n _),
    hh,Matrix.mul_one,hM]

lemma columns_reverse (ha : A.det ≠ 0) (hu : Uᴴ * U = 1) :
    ∑ i : Fin n, exp (-logarithms A i.val/2) ≤ ∑ j, √(colLength (A⁻¹ᴴ * U) j) := by
  obtain ⟨L,M,hL,hM,he⟩ := (canonical ha).factors
  have hv := product_isometry hM hu
  have hi := inverse_adjoint_factors ha hL hM he
  rw [hi,Matrix.mul_assoc]
  exact column_compare hL hv (fun i => -logarithms A i)

lemma column_square (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (g : ℕ → ℝ) :
    ∑ i : Fin n, exp (2*g i.val) = ∑ j, colLength (U * stretches n g * V) j ^ 2 := by
  conv_rhs =>
    arg 2; ext j
    rw [column_formula hu, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul,unit_row hv,one_mul,sq,← Real.exp_add,two_mul]

lemma columns_forward_sq (ha : A.det ≠ 0) :
    ∑ i : Fin n, exp (2*logarithms A i.val) = ∑ j, colLength A j ^ 2 := by
  obtain ⟨L,M,hL,hM,he⟩ := (canonical ha).factors
  conv_rhs => rw [he]
  exact column_square hL hM _

lemma columns_backward_sq (ha : A.det ≠ 0) :
    ∑ i : Fin n, exp (-(2*logarithms A i.val)) = ∑ j, colLength A⁻¹ᴴ j ^ 2 := by
  obtain ⟨L,M,hL,hM,he⟩ := (canonical ha).factors
  rw [inverse_adjoint_factors ha hL hM he]
  simpa only [mul_neg] using column_square hL hM (fun i => -logarithms A i)

lemma adjoint_diagonal {L M : SquareMatrix n} {g : ℕ → ℝ}
    (hL : Lᴴ * L = 1) (hM : Mᴴ * M = 1) (he : A = L * stretches n g * M)
    (hu : Uᴴ * U = 1) :
    ∑ i : Fin n, exp (g i.val/2) ≤ ∑ j, √(colLength (Aᴴ * U) j) := by
  have hl : Lᴴᴴ * Lᴴ = 1 := by rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp hL]
  have hm : Mᴴᴴ * Mᴴ = 1 := by rw [conjTranspose_conjTranspose,mul_eq_one_comm.mp hM]
  rw [he,conjTranspose_mul,conjTranspose_mul,stretches_adjoint,
    ← Matrix.mul_assoc Mᴴ,Matrix.mul_assoc _ Lᴴ U]
  exact column_compare hm (product_isometry hl hu) g

lemma columns_adjoint (ha : A.det ≠ 0) (hu : Uᴴ * U = 1) :
    ∑ i : Fin n, exp (logarithms A i.val / 2) ≤ ∑ j, √(colLength (Aᴴ * U) j) := by
  obtain ⟨L,M,hL,hM,he⟩ := (canonical ha).factors
  exact adjoint_diagonal hL hM he hu

lemma columns_inverse (ha : A.det ≠ 0) (hu : Uᴴ * U = 1) :
    ∑ i : Fin n, exp (-logarithms A i.val / 2) ≤ ∑ j, √(colLength (A⁻¹ * U) j) := by
  obtain ⟨L,M,hL,hM,he⟩ := (canonical ha).factors
  simpa only [conjTranspose_conjTranspose] using
    adjoint_diagonal hL hM (inverse_adjoint_factors ha hL hM he) hu

lemma adjoint_square (A : SquareMatrix n) :
    ∑ j, colLength Aᴴ j ^ 2 = ∑ j, colLength A j ^ 2 := by
  have hh (B : SquareMatrix n) (j : Fin n) : colLength B j ^ 2 = ∑ i, ‖B i j‖^2 := by
    rw [colLength,gram_diagonal,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [hh,conjTranspose_apply,norm_star]
  rw [Finset.sum_comm]

end Kpz.Profile.UniformColour.Certificate.Angular
