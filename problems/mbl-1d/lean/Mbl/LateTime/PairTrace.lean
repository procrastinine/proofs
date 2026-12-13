module

public import Mbl.LateTime.Commutator

/-!
# Transition probabilities and the trace of the averaged product

Each of the two permutations contributes a sum of diagonal products
weighted by transition probabilities of the other observable. Their
intersection subtracts one copy of the fourth diagonal moment.
-/

@[expose] public section
noncomputable section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory

variable {ι : Type*} {X Y : Matrix ι ι ℂ}

/-- Energy-basis expectation when X is an observable in energy coordinates. -/
def expectation (X : Matrix ι ι ℂ) (i : ι) := (X i i).re

lemma real_diagonal (hX : X.IsHermitian) (i : ι) :
    (expectation X i : ℂ) = X i i :=
  Complex.conj_eq_iff_re.mp (hX.apply _ _)

lemma diagonal_square (hX : X.IsHermitian) (i : ι) :
    Complex.normSq (X i i) = expectation X i ^ 2 := by
  simpa only [real_diagonal hX, sq] using Complex.normSq_ofReal (expectation X i)

private lemma term (hX : X.IsHermitian) (hY : Y.IsHermitian) (i j : ι) :
    (X i i * Y i j * X j j * Y j i).re =
      expectation X i * expectation X j * Complex.normSq (Y i j) := by
  have hh : X i i * Y i j * X j j * Y j i =
      ((expectation X i * expectation X j * Complex.normSq (Y i j) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul, real_diagonal hX, real_diagonal hX,
      ← Complex.mul_conj, ← Complex.star_def, hY.apply j i]
    ring
  rw [hh, Complex.ofReal_re]

variable [Fintype ι]

/-- The second moment in one basis vector. -/
def secondMoment (X : Matrix ι ι ℂ) (i : ι) := ∑ j, Complex.normSq (X i j)

lemma secondMoment_eq (hX : X.IsHermitian) (i : ι) :
    (secondMoment X i : ℂ) = (X * X) i i := by
  rw [secondMoment, Complex.ofReal_sum, Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [← Complex.mul_conj, ← Complex.star_def, hX.apply j i]

lemma secondMoment_column (hX : X.IsHermitian) (j : ι) :
    ∑ i, Complex.normSq (X i j) = secondMoment X j := by
  refine sum_congr rfl fun i _ => ?_
  rw [← hX.apply i j, Complex.star_def, Complex.normSq_conj]

def transition (X Y : Matrix ι ι ℂ) :=
  ∑ i, ∑ j, expectation X i * expectation X j * Complex.normSq (Y i j)

def diagonalMoment (X Y : Matrix ι ι ℂ) :=
  ∑ i, expectation X i ^ 2 * expectation Y i ^ 2

/-- The change of the diagonal along transitions of the other observable. -/
def variation (X Y : Matrix ι ι ℂ) :=
  ∑ i, ∑ j, (expectation X i - expectation X j)^2 * Complex.normSq (Y i j)

lemma variation_nonneg (X Y : Matrix ι ι ℂ) : 0 ≤ variation X Y :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)

variable [DecidableEq ι]

private lemma pair_trace_entry (hX : X.IsHermitian) (hY : Y.IsHermitian) (i j : ι) :
    (pairPart X Y X i j * Y j i).re =
      expectation X i * expectation X j * Complex.normSq (Y i j) +
      if i = j then (∑ k, expectation Y i * expectation Y k * Complex.normSq (X i k)) -
        expectation X i ^ 2 * expectation Y i ^ 2 else 0 := by
  rw [pairPart, of_apply]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, ite_eq_left rfl, sum_mul, Complex.re_sum, diagonal_square hY]
    have ht (k : ι) : (X i k * Y k k * X k i * Y i i).re =
        expectation Y i * expectation Y k * Complex.normSq (X i k) := by
      rw [← term hY hX]
      congr 1
      ring
    simp_rw [ht]
    ring
  · rw [ite_eq_right hij, ite_eq_right hij, add_zero]
    exact term hX hY i j

theorem pair_trace (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (trace (pairPart X Y X * Y)).re =
      transition X Y + transition Y X - diagonalMoment X Y := by
  simp only [trace, diag_apply, Matrix.mul_apply, Complex.re_sum,
    pair_trace_entry hX hY, sum_add_distrib, transition, diagonalMoment]
  simp [sum_sub_distrib, add_sub_assoc]

theorem pairProduct_trace {U A B : Matrix ι ι ℂ} (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (trace (pairProduct U A B)).re =
      transition (coords U A) (coords U B) + transition (coords U B) (coords U A) -
      diagonalMoment (coords U A) (coords U B) := by
  rw [← coords_trace hU, pairProduct, coords_mul hU]
  have hi (Z : Matrix ι ι ℂ) : coords U (coords (star U) Z) = Z := by
    simpa only [star_star] using coords_inv (Unitary.star_mem hU) Z
  rw [hi]
  exact pair_trace (coords_hermitian U hA) (coords_hermitian U hB)

theorem row_probability (hY : Y.IsHermitian) (hy : Y * Y = 1) (i : ι) :
    ∑ j, Complex.normSq (Y i j) = 1 := by
  have hh := secondMoment_eq hY i
  rw [hy,Matrix.one_apply_eq] at hh
  exact (Complex.ofReal_injective (by simpa only [Complex.ofReal_one] using hh :
    (secondMoment Y i : ℂ) = ((1:ℝ) : ℂ)))

theorem column_probability (hY : Y.IsHermitian) (hy : Y * Y = 1) (j : ι) :
    ∑ i, Complex.normSq (Y i j) = 1 := by
  exact (secondMoment_column hY j).trans (row_probability hY hy j)

omit [DecidableEq ι] in
theorem transition_variation (X : Matrix ι ι ℂ) (hY : Y.IsHermitian) :
    2 * transition X Y + variation X Y = 2 * ∑ i, expectation X i ^ 2 * secondMoment Y i := by
  have hs : 2 * transition X Y + variation X Y =
      (∑ i, ∑ j, expectation X i ^ 2 * Complex.normSq (Y i j)) +
      (∑ i, ∑ j, expectation X j ^ 2 * Complex.normSq (Y i j)) := by
    simp only [transition, variation, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [hs, sum_comm (f := fun i j => expectation X j ^ 2 * Complex.normSq (Y i j))]
  have hh (i) : ∑ j, Complex.normSq (Y i j) = secondMoment Y i := rfl
  simp only [← mul_sum, hh, secondMoment_column hY, two_mul]

end Mbl.LateTime
