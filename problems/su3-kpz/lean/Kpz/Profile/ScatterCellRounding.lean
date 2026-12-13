import Kpz.Profile.ScatterWeightBounds

/-!
# Rounding the continuum width

At mesh 1/N the left endpoint differs from any point of its cell by
at most 1/N. Only cells overlapping the cutoff band can contribute.
-/

noncomputable section

open Set

namespace Kpz.Profile.Scatter.Cell

variable {ε N r : ℝ}

def band (ε N : ℝ) := Icc (ε - 2 / N) (2 * ε + 2 / N)

def inCell (ε N r : ℝ) : Prop :=
  (⌊N * r⌋₊ : ℝ) ∈ Icc (ε * N - 1) (2 * (ε * N) + 1)

lemma inCell_of_continuum (he : 0 < ε) (hn : 0 < N)
    (hr : r ∈ Icc ε (2 * ε)) : inCell ε N r := by
  have hp : 0 < r := he.trans_le hr.1
  have hi := Nat.lt_floor_add_one (N * r)
  have hl := Nat.floor_le (show 0 ≤ N * r by positivity)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hr.1 hn.le]
  nlinarith [mul_le_mul_of_nonneg_left hr.2 hn.le]

lemma inCell.positive (hr : inCell ε N r) (hn : 0 < N) (hm : 4 ≤ ε * N) : 0 < r := by
  by_contra! h
  have hi := hr.1
  rw [Nat.floor_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hn.le h), Nat.cast_zero] at hi
  linarith

lemma inCell.subset (hr : inCell ε N r) (hn : 0 < N) (hm : 4 ≤ ε * N) : r ∈ band ε N := by
  have hp := hr.positive hn hm
  have hi := Nat.lt_floor_add_one (N * r)
  have hl := Nat.floor_le (show 0 ≤ N * r by positivity)
  constructor
  · rw [sub_le_comm, le_div_iff₀ hn]
    nlinarith [hr.1]
  rw [← sub_le_iff_le_add', le_div_iff₀ hn]
  nlinarith [hr.2]

lemma inCell.distance (hr : inCell ε N r) (he : 0 < ε) (hn : 0 < N) (hm : 4 ≤ ε * N) :
    |(⌊N * r⌋₊ : ℝ) / (ε * N) - r / ε| ≤ (ε * N)⁻¹ := by
  have hp := hr.positive hn hm
  have hi := Nat.lt_floor_add_one (N * r)
  have hl := Nat.floor_le (show 0 ≤ N * r by positivity)
  rw [show r / ε = N * r / (ε * N) by field_simp, ← sub_div, abs_div,
    abs_of_pos (mul_pos he hn), ← one_div]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)

lemma band_bounds (he : 0 < ε) (hu : ε < 1/4) (hn : 0 < N) (hm : 4 ≤ ε * N)
    (hr : r ∈ band ε N) : 0 < r ∧ r ≤ 1 ∧ 1 ≤ (⌊N * r⌋₊ : ℝ) ∧ (⌊N * r⌋₊ : ℝ) ≤ N := by
  have h : 2 / N ≤ ε / 2 := (div_le_iff₀ hn).mpr (by linarith)
  have hp : 0 < r := by linarith [hr.1]
  have hl : r ≤ 1 := by linarith [hr.2]
  refine ⟨hp, hl, ?_, ?_⟩
  · have hi := Nat.lt_floor_add_one (N * r)
    have hz : ε - r ≤ 2 / N := sub_le_comm.mp hr.1
    nlinarith [(le_div_iff₀ hn).mp hz]
  exact (Nat.floor_le (show 0 ≤ N * r by positivity)).trans (mul_le_of_le_one_right hn.le hl)

end Kpz.Profile.Scatter.Cell
