import Gacs.CorrelationTrace
import Gacs.CorrelationMatrix

/-!
# A rank bound for a weighted square of the density matrix

Arithmetic and geometric means bridge the index arrangement used for
the trace and the one used for the correlation matrix.
-/

noncomputable section
namespace Gacs.Correlation
open Matrix Finset
open scoped ComplexConjugate

variable {I J E : Type*} [Fintype I] [Fintype J] [Fintype E]
  [DecidableEq I] [DecidableEq J]

def cross (M : Matrix (I × J) (I × J) ℂ) (a : I → ℝ) (b : J → ℝ)
    (z y : I × J) := ‖rescale M a b (z.1,y.1) (z.2,y.2)‖^2

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem cross_entry (M : Matrix (I × J) (I × J) ℂ) (a : I → ℝ) (b : J → ℝ)
    (z y : I × J) :
    cross M a b z y = (a z.1 * b y.2)^2 * ‖M z y‖^2 := by
  simp only [cross,rescale,regroup,Matrix.of_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,Prod.mk.eta]
  ring

omit [DecidableEq I] [DecidableEq J] in
theorem cross_sum (M : Matrix (I × J) (I × J) ℂ) (a : I → ℝ) (b : J → ℝ) :
    ∑ z, ∑ y, cross M a b z y = hs (rescale M a b) := by
  simp only [hs,cross,Fintype.sum_prod_type]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

omit [DecidableEq I] [DecidableEq J] in
theorem weighted_le {M : Matrix (I × J) (I × J) ℂ} (h : M.IsHermitian)
    (a : I → ℝ) (b : J → ℝ) :
    weighted M (fun z => a z.1*b z.2) ≤ hs (rescale M a b) := by
  have he (z y : I × J) : 2 * (a z.1 * b z.2 * (a y.1 * b y.2) * ‖M z y‖^2) ≤
      cross M a b z y + cross M a b y z := by
    have hy : M y z = conj (M z y) := by
      rw [← Complex.star_def,← conjTranspose_apply,h.eq]
    rw [cross_entry,cross_entry,hy,Complex.norm_conj]
    linarith only [mul_nonneg (sq_nonneg (a z.1*b y.2-a y.1*b z.2)) (sq_nonneg ‖M z y‖)]
  have hb := sum_le_sum (s := univ) fun z _ => sum_le_sum (s := univ) fun y _ => he z y
  simp only [sum_add_distrib,← mul_sum] at hb
  have hs := sum_comm (s := univ) (t := univ) (f := fun y z => cross M a b z y)
  rw [hs,cross_sum] at hb
  unfold weighted
  linarith

def densityScale (a : I → ℝ) (b : J → ℝ) (z : I × J) :=
  invRoot (a z.1)*invRoot (b z.2)

theorem diagonal_le_rank (A : Matrix (I × J) E ℂ) {a : I → ℝ} {b : J → ℝ}
    (hl : HasWeights (rows A) a) (hr : HasWeights (cols A) b)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    ∑ e, (overlap (weight A) (densityScale a b) e)^2 ≤ (regroup (A*Aᴴ)).rank := by
  exact (gram_bound A (densityScale a b)).trans
    ((weighted_le (isHermitian_mul_conjTranspose_self A) (invRoot ∘ a) (invRoot ∘ b)).trans
      (normalized_square A hl hr ha hb))

end Gacs.Correlation
