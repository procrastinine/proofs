module

public import Mbl.LateTime.Trace
public import Mbl.Probability.Packet

/-!
# Bounding eigenstate fluctuations by local commutators

The squared norm of a column of the first commutator equals the
inner product of the off-diagonal part of the original column with
the corresponding column of the second commutator. No spectral gap
or simplicity is required for this estimate.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory Probability Probability.Packet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H U A B X : Matrix ι ι ℂ} {E : ι → ℝ}

def commutator (H X : Matrix ι ι ℂ) := H * X - X * H

def speedSq (H X : Matrix ι ι ℂ) := star (commutator H X) * commutator H X

def acceleration (H X : Matrix ι ι ℂ) := commutator H (commutator H X)

/-- Column after removing the diagonal term. -/
def centered (X : Matrix ι ι ℂ) (i : ι) := fun j => if j = i then 0 else X j i

lemma centered_size (hX : X.IsHermitian) (i : ι) :
    size (centered X i)^2 = variance X i := by
  rw [variance, ← diagonal_square hX, ← secondMoment_column hX, size_sq]
  rw [← sum_erase_add univ (fun j => ‖centered X i j‖^2) (mem_univ i),
    ← sum_erase_add univ (fun j => Complex.normSq (X j i)) (mem_univ i)]
  rw [add_sub_cancel_right, show centered X i i = 0 from ite_eq_left rfl, norm_zero,
    zero_pow (by decide : 2 ≠ 0), add_zero]
  refine sum_congr rfl fun j hj => ?_
  simp only [centered, ite_eq_right (mem_erase.mp hj).1, Complex.normSq_eq_norm_sq]

lemma col_bound (X : Matrix ι ι ℂ) (i : ι) : size (X.col i) ≤ ‖X‖ := by
  have hs : size (Pi.single i (1:ℂ)) = 1 := by
    apply size_unit
    simp [dotProduct, Pi.single_apply, apply_ite star]
  simpa only [mulVec_single_one, hs, mul_one] using size_mulVec X (Pi.single i (1:ℂ))

lemma column_identity (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (A : Matrix ι ι ℂ) (i : ι) :
    star (centered (coords U A) i) ⬝ᵥ (coords U (acceleration H A)).col i =
      (size ((coords U (commutator H A)).col i) : ℂ)^2 := by
  rw [← dot_self]
  refine sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply, centered, Matrix.col_apply, acceleration,
    commutator, coords_commutator_apply hU hE, star_mul, Complex.star_def, Complex.conj_ofReal]
  by_cases hj : j = i
  · simp [hj]
  rw [ite_eq_right hj]
  ring

theorem fluctuation_bound (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hA : A.IsHermitian) (i : ι) :
    size ((coords U (commutator H A)).col i) ^ 4 ≤
      variance (coords U A) i * ‖acceleration H A‖ ^ 2 := by
  have hh := dot_bound (centered (coords U A) i) ((coords U (acceleration H A)).col i)
  rw [column_identity hU hE, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (size_nonneg _)] at hh
  have ht := hh.trans (mul_le_mul_of_nonneg_left
    ((col_bound _ i).trans_eq (coords_norm hU _)) (size_nonneg _))
  have hs := pow_le_pow_left₀ (sq_nonneg _) ht 2
  rw [← pow_mul, mul_pow, centered_size (coords_hermitian U hA)] at hs
  exact hs

lemma speed_product_entry (hU : U ∈ unitary (Matrix ι ι ℂ)) (A B : Matrix ι ι ℂ) (i : ι) :
    coords U (speedSq H A * speedSq H B) i i =
      elem ((coords U (commutator H A)).col i)
        (coords U (commutator H A * star (commutator H B)))
        ((coords U (commutator H B)).col i) := by
  simp only [speedSq, coords_mul hU, coords_star]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (coords U (commutator H A))]
  simp only [elem, Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply,
    dotProduct, mulVec, Matrix.col_apply, Pi.star_apply]

theorem speed_product_bound (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : ι) :
    ‖coords U (speedSq H A * speedSq H B) i i‖ ^ 4 ≤
      ‖commutator H A * star (commutator H B)‖ ^ 4 *
      ‖acceleration H A‖ ^ 2 * ‖acceleration H B‖ ^ 2 *
      (variance (coords U A) i * variance (coords U B) i) := by
  rw [speed_product_entry hU]
  refine (pow_le_pow_left₀ (norm_nonneg _) (elem_bound _ _ _) 4).trans ?_
  rw [mul_pow, mul_pow, coords_norm hU, mul_assoc]
  have hx := fluctuation_bound hU hE hA i
  have hy := fluctuation_bound hU hE hB i
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hx hy (by positivity)
    (mul_nonneg (variance_nonneg (coords_hermitian U hA) _) (sq_nonneg _))) (by positivity)).trans_eq ?_
  ring

end Mbl.LateTime
