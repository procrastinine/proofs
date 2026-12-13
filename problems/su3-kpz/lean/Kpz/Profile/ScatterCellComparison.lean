import Kpz.Profile.ScatterCellRounding

/-!
# The pointwise quantum to classical estimate on a cell

For either Green weight, each cell has error at most a constant times
the reciprocal scaled width 1/(εN), with the full momentum or frequency
decay. In particular the estimate is integrable over all rapidities.
-/

noncomputable section

open Set

namespace Kpz.Profile.Scatter.Cell

variable {C : Cutoff} {d a : ℕ} {j : Fin 2} {ε N r B : ℝ}

def scaledWeight (C : Cutoff) (d a : ℕ) (j : Fin 2) (ε N r v : ℝ) :=
  N ^ (4 + j.val) * widthWeight C d a j (ε * N) (⌊N * r⌋₊ : ℝ) (N * v)

lemma direction_scale (ε : ℝ) (hn : 0 < N) (v : ℝ) :
    direction (ε * N) (N * v) = direction ε v := by
  have h : ε * N + |N * v| = N * (ε + |v|) := by rw [abs_mul, abs_of_pos hn]; ring
  rw [direction, direction, h, mul_div_mul_left _ _ hn.ne', mul_comm ε, mul_div_mul_left _ _ hn.ne']

lemma scaledWeight_eq (C : Cutoff) (d a : ℕ) (j : Fin 2) (he : 0 < ε)
    (hn : 0 < N) (r v : ℝ) :
    scaledWeight C d a j ε N r v =
      difference (weighted C d a j) ((⌊N * r⌋₊ : ℝ) / (ε * N)) (ε * N)⁻¹
        (direction ε v) / (ε + |v|) ^ (4 + j.val) := by
  have h : ε * N + |N * v| = N * (ε + |v|) := by rw [abs_mul, abs_of_pos hn]; ring
  rw [scaledWeight, weight_at_ratio C d a j (mul_pos he hn), direction_scale ε hn, h,
    mul_pow, ← mul_div_assoc, mul_div_mul_left _ _ (pow_ne_zero _ hn.ne')]

lemma weights_zero (C : Cutoff) (d a : ℕ) (j : Fin 2) (he : 0 < ε)
    (hn : 0 < N) (hr : ¬ inCell ε N r) (v : ℝ) :
    scaledWeight C d a j ε N r v = 0 ∧ continuumWeight C d j ε r v = 0 := by
  exact ⟨by rw [scaledWeight, widthWeight_zero C d a j (mul_pos he hn) hr, mul_zero],
    continuumWeight_zero C d j he (hr ∘ inCell_of_continuum he hn) v⟩

lemma off_band (C : Cutoff) (d a : ℕ) (j : Fin 2) (he : 0 < ε)
    (hn : 0 < N) (hm : 4 ≤ ε * N) (hr : r ∉ band ε N) (v : ℝ) :
    scaledWeight C d a j ε N r v = 0 ∧ continuumWeight C d j ε r v = 0 :=
  weights_zero C d a j he hn (fun h => hr (h.subset hn hm)) v

namespace Bounds

variable (b : Bounds (weighted C d a j) B)

include b

theorem scaled_bound (he : 0 < ε) (hn : 0 < N) (hm : 4 ≤ ε * N) (r v : ℝ) :
    |scaledWeight C d a j ε N r v| ≤ 2 * B / (ε + |v|) ^ (4 + j.val) := by
  have hp : 0 < (ε + |v|) ^ (4 + j.val) := by positivity
  by_cases hr : inCell ε N r
  · rw [scaledWeight_eq C d a j he hn, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (b.difference_bound (direction_mem he v)
      (cell_ratio hm hr) (inverse_scale hm)) hp.le
  rw [(weights_zero C d a j he hn hr v).1, abs_zero]
  have := b.positive
  positivity

theorem scaled_error (hd : 1 ≤ d) (ha : 1 ≤ a)
    (he : 0 < ε) (hn : 0 < N) (hm : 4 ≤ ε * N) (r v : ℝ) :
    |scaledWeight C d a j ε N r v - continuumWeight C d j ε r v| ≤
      4 * B / (ε * N) / (ε + |v|) ^ (4 + j.val) := by
  have hp : 0 < (ε + |v|) ^ (4 + j.val) := by positivity
  by_cases hr : inCell ε N r
  · have hz := cell_ratio hm hr
    have hh := inverse_scale hm
    have hy := hr.distance he hn hm
    rw [scaledWeight_eq C d a j he hn,
      continuum_at_ratio C hd ha j he (cell_center hh hz hy),
      ← sub_div, abs_div, abs_of_pos hp, div_eq_mul_inv (4 * B)]
    exact div_le_div_of_nonneg_right (b.difference_error (direction_mem he v) hz hh hy) hp.le
  obtain ⟨h₁, h₂⟩ := weights_zero C d a j he hn hr v
  rw [h₁, h₂, sub_zero, abs_zero]
  have := b.positive
  positivity

end Bounds

end Kpz.Profile.Scatter.Cell
