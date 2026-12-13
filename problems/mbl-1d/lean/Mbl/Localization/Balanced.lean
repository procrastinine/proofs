module

public import Mbl.Localization.WaveCurrent

/-!
# Assigning modes by their amplitudes at the two ends

Assign each mode to the end with larger total absolute amplitude. At a
site on the opposite end, its squared amplitude is dominated by products
with amplitudes at the assigned end. Summing this inequality controls
the Euclidean norms of the unwanted rows in the two spectral filters.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset

namespace Modes

variable {I : Type*} [Fintype I] [DecidableEq I] {H : Matrix I I ℝ}
    {L R : Finset I} {M : ℝ} {i : I}

/-- Total absolute amplitude of a mode on a contact. -/
def weight (U : Modes H) (S : Finset I) (k : I) := ∑ j ∈ S, |U.entry k j|

/-- Eigenvalues assigned to the left contact by comparing amplitudes
on the two contacts. The complementary eigenvalues go to the right. -/
def balance (U : Modes H) (L R : Finset I) (k : I) :=
  if U.weight R k ≤ U.weight L k then U.energy k else 0

variable (U : Modes H)

theorem balance_le (he : ∀ k, |U.energy k| ≤ M) (L R : Finset I) (k : I) :
    |U.balance L R k| ≤ M ∧ |U.energy k - U.balance L R k| ≤ M := by
  have hm := (abs_nonneg _).trans (he k)
  unfold balance
  split <;> simp [he k, hm]

theorem balance_complement (L R : Finset I) :
    H - U.filtered (U.balance L R) = U.filtered (U.energy - U.balance L R) := by
  have h : U.filtered U.energy - U.filtered (U.balance L R) =
      U.filtered (U.energy - U.balance L R) := by
    ext i j
    simp only [filtered, Matrix.of_apply, Matrix.sub_apply, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib]
  rwa [U.resolution] at h

/-- For every mode with nonzero coefficient, assume its total amplitude
is at least as large on the other contact. Only correlations to that
contact are then needed to bound the row. -/
theorem weak_row {e w : I → ℝ} (he : ∀ k, |e k| ≤ M)
    (ha : ∀ k, e k ≠ 0 → U.weight L k ≤ U.weight R k) (hi : i ∈ L)
    (hw : ∀ j ∈ R, 0 ≤ w j) (hc : ∀ j ∈ R, U.overlap i j ≤ w j ^ 2) :
    ∑ j, U.filtered e i j ^ 2 ≤ (M * ∑ j ∈ R, w j) ^ 2 := by
  have h (k : I) : (e k * U.entry k i) ^ 2 ≤
      M ^ 2 * (∑ j ∈ R, |U.entry k i| * |U.entry k j|) := by
    rw [← Finset.mul_sum]
    by_cases ht : e k = 0
    · rw [ht, zero_mul]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · have hh : |U.entry k i| ≤ ∑ j ∈ R, |U.entry k j| :=
        (Finset.single_le_sum (f := fun j => |U.entry k j|) (fun j _ => abs_nonneg _)
          hi).trans (ha k ht)
      rw [mul_pow, ← sq_abs (e k), ← sq_abs (U.entry k i), sq |U.entry k i|]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (he k) _)
        (mul_le_mul_of_nonneg_left hh (abs_nonneg _)) (by positivity) (sq_nonneg _)
  rw [U.filtered_row, mul_pow]
  refine (Finset.sum_le_sum fun k _ => h k).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hc).trans
    (Finset.sum_sq_le_sq_sum_of_nonneg hw)) (sq_nonneg _)

/-- Euclidean norm bound at the left end for the filter assigned to
the right. -/
theorem balance_left {w : I → ℝ} (he : ∀ k, |U.energy k| ≤ M) (hi : i ∈ L)
    (hw : ∀ j ∈ R, 0 ≤ w j) (hc : ∀ j ∈ R, U.overlap i j ≤ w j ^ 2) :
    ∑ j, (H - U.filtered (U.balance L R)) i j ^ 2 ≤ (M * ∑ j ∈ R, w j) ^ 2 := by
  rw [U.balance_complement]
  refine U.weak_row (fun k => (U.balance_le he L R k).2) ?_ hi hw hc
  intro k hk
  by_contra! hn
  simp [balance, hn.le] at hk

/-- Euclidean norm bound at the right end for the filter assigned to
the left. -/
theorem balance_right {w : I → ℝ} (he : ∀ k, |U.energy k| ≤ M) (hi : i ∈ R)
    (hw : ∀ j ∈ L, 0 ≤ w j) (hc : ∀ j ∈ L, U.overlap j i ≤ w j ^ 2) :
    ∑ j, U.filtered (U.balance L R) i j ^ 2 ≤ (M * ∑ j ∈ L, w j) ^ 2 := by
  refine U.weak_row (fun k => (U.balance_le he L R k).1) ?_ hi hw ?_
  · intro k hk
    by_contra hn
    simp [balance, hn] at hk
  · intro j hj
    have hh : U.overlap i j = U.overlap j i :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hh]
    exact hc j hj

end Modes

end Mbl.Localization
