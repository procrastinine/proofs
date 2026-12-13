module

public import Mbl.Localization.Transfer
public import Mbl.Localization.Modes

/-!
# Eigenfunction correlators from two windows

At every energy, at least one of two principal determinants must be large
outside the common resonance event. Attenuate each mode through whichever
window works for its energy. Completeness at the boundary sites lets us
sum over the modes without paying for the number of eigenvectors.

-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory
open scoped ENNReal

variable {I : Type*} [DecidableEq I] [Fintype I]

namespace Modes

variable {H : Matrix I I ℝ} (U : Modes H)

/-- The eigenfunction correlator bounds transition amplitudes at all times. -/
def overlap (i j : I) : ℝ := ∑ a, |U.entry a i| * |U.entry a j|

theorem overlap_nonneg (i j : I) : 0 ≤ U.overlap i j :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

theorem square_sum (i : I) : ∑ a, U.entry a i ^ 2 = 1 := by
  simpa only [sq, ite_true] using U.complete i i

theorem overlap_le_one (i j : I) : U.overlap i j ≤ 1 := by
  have hb : 2 * U.overlap i j ≤ ∑ a, (U.entry a i ^ 2 + U.entry a j ^ 2) := by
    rw [overlap, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    nlinarith [sq_nonneg (|U.entry a i| - |U.entry a j|),
      sq_abs (U.entry a i), sq_abs (U.entry a j)]
  rw [Finset.sum_add_distrib, U.square_sum, U.square_sum] at hb
  linarith

theorem boundary_sum (s : Finset I) (j : I) :
    ∑ a, ((∑ k ∈ s, |U.entry a k|) * |U.entry a j|) ≤ s.card := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun k _ => U.overlap_le_one k j).trans_eq (by simp)

end Modes

variable {A : Matrix I I ℝ} {x : I → ℝ} {g M δ : ℝ} {d e : I → ℕ} {r : ℕ} {i j : I}

/-- The transfer bound only uses a nonresonant window at one of the two
sites for each energy. No global level separation is required. -/
theorem pair_transfer (h : Hopping A g) (hd : OneStep A d) (he : OneStep A e)
    (hg : 0 < g) (hg' : g ≤ 1) (hm : DiagonalBound A x M)
    (hi : d i = 0) (hj : e j = 0)
    (hn : ¬ ∃ z, |principal A (window d r) x z| < δ ∧ |principal A (window e r) x z| < δ)
    (U : Modes (A + diagonal x)) :
    δ * U.overlap i j ≤
      (2 * M + 2) ^ (window d r).card * g ^ (r + 1) * (shell d r).card +
      (2 * M + 2) ^ (window e r).card * g ^ (r + 1) * (shell e r).card := by
  let b (f : I → ℕ) := (2 * M + 2) ^ (window f r).card * g ^ (r + 1)
  let term (f : I → ℕ) (j a : I) := (∑ k ∈ shell f r, |U.entry a k|) * |U.entry a j|
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm i)
  have bn (f) : 0 ≤ b f := by unfold b; positivity
  have tn (f j a) : 0 ≤ term f j a := by unfold term; positivity
  rw [Modes.overlap, Finset.mul_sum]
  calc
    _ ≤ ∑ a, (b d * term d j a + b e * term e i a) := by
      refine Finset.sum_le_sum fun a _ => ?_
      by_cases hd' : δ ≤ |principal A (window d r) x (U.energy a)|
      · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (bn _) (tn _ _ _))
        rw [← mul_assoc]
        have ht := (mul_le_mul_of_nonneg_right hd' (abs_nonneg _)).trans
          (window_transfer h hd hg hg' hm (U.eigen a) hi r)
        exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans_eq (mul_assoc _ _ _)
      · have he' : δ ≤ |principal A (window e r) x (U.energy a)| :=
          le_of_not_gt fun ht => hn ⟨_, lt_of_not_ge hd', ht⟩
        refine le_add_of_nonneg_of_le (mul_nonneg (bn _) (tn _ _ _)) ?_
        rw [mul_comm |U.entry a i|, ← mul_assoc]
        have ht := (mul_le_mul_of_nonneg_right he' (abs_nonneg _)).trans
          (window_transfer h he hg hg' hm (U.eigen a) hj r)
        exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans_eq (mul_assoc _ _ _)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (U.boundary_sum _ _) (bn _))
        (mul_le_mul_of_nonneg_left (U.boundary_sum _ _) (bn _))

end Mbl.Localization
