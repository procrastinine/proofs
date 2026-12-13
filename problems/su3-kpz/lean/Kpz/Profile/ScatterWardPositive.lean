import Kpz.Profile.ScatterGapAverage

/-!
# A partial trace bound for positive matrices

A positive block matrix is a Gram matrix of its block rows. A
Cauchy–Schwarz estimate for two rows bounds each off-diagonal
block by the adjoining diagonal blocks. Positivity of the diagonal
blocks then bounds their total squared norm by the squared norm
of their sum.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.CurrentBound

namespace Kpz.Profile.Scatter.Ward

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d : ℕ} [NeZero d]

lemma rectangular_gram (X Y : Matrix ι κ ℂ) :
    hn (X * Yᴴ)^2 = (trace ((Yᴴ * Y) * (Xᴴ * X))).re := by
  rw [hn_sq, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    trace_mul_cycle, ← Matrix.mul_assoc, Matrix.mul_assoc (Yᴴ * Y)]

lemma rectangular_square (X : Matrix ι κ ℂ) : hn (X * Xᴴ)^2 = hn (Xᴴ * X)^2 := by
  rw [rectangular_gram, hn_sq, conjTranspose_mul, conjTranspose_conjTranspose]

lemma rectangular_bound (X Y : Matrix ι κ ℂ) :
    hn (X * Yᴴ)^2 ≤ (hn (X * Xᴴ)^2 + hn (Y * Yᴴ)^2) / 2 := by
  have he := sq_nonneg (hn (Xᴴ * X - Yᴴ * Y))
  rw [hn_sub_sq, conjTranspose_mul, conjTranspose_conjTranspose] at he
  rw [rectangular_square X, rectangular_square Y, rectangular_gram]
  linarith

lemma gram_nonneg (X Y : Matrix ι κ ℂ) :
    0 ≤ (trace ((X * Xᴴ)ᴴ * (Y * Yᴴ))).re := by
  have he := sq_nonneg (hn (Yᴴ * (Xᴴ)ᴴ))
  rw [rectangular_gram, conjTranspose_conjTranspose, conjTranspose_conjTranspose] at he
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  exact he

lemma diagonal_mass (M : Fin d → Matrix ι ι ℂ)
    (h : ∀ i j, 0 ≤ (trace ((M i)ᴴ * M j)).re) :
    (∑ i, hn (M i)^2) ≤ hn (∑ i, M i)^2 := by
  rw [hn_sq, conjTranspose_sum, Matrix.sum_mul, trace_sum, Complex.re_sum]
  refine sum_le_sum fun i _ => ?_
  rw [hn_sq, Matrix.mul_sum, trace_sum, Complex.re_sum]
  exact single_le_sum (f := fun j => (trace ((M i)ᴴ * M j)).re) (fun j _ => h i j) (mem_univ i)

lemma gram_sum (X : Fin d → Matrix ι κ ℂ) :
    (∑ i, hn (X i * (X i)ᴴ)^2) ≤ hn (∑ i, X i * (X i)ᴴ)^2 :=
  diagonal_mass (fun i => X i * (X i)ᴴ) (fun i j => gram_nonneg (X i) (X j))

def row (A : Gap.Tensor ι d) (i : Fin d) : Matrix ι (Fin d × ι) ℂ :=
  Matrix.of fun a b => A i b.1 a b.2

lemma row_product (A : Gap.Tensor ι d) (i j : Fin d) :
    (A * Aᴴ) i j = row A i * (row A j)ᴴ := by
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, row, Matrix.of_apply,
    conjTranspose_apply]
  rfl

lemma positive_partial (A : Gap.Tensor ι d) :
    hn (flatten (A * Aᴴ))^2 ≤ d * hn (trace (A * Aᴴ))^2 := by
  rw [Gap.flatten_energy, Gap.mass]
  simp only [trace, diag_apply, row_product]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    rectangular_bound (row A i) (row A j)).trans ?_
  simp only [← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum]
  have he := mul_le_mul_of_nonneg_left (gram_sum (row A)) (Nat.cast_nonneg (α := ℝ) d)
  linarith only [he]

end Kpz.Profile.Scatter.Ward
