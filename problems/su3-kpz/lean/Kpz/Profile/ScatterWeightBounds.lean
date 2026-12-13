import Kpz.Profile.ScatterContinuumScale

/-!
# Uniform momentum and frequency tails

The estimates hold on the whole rapidity axis. In particular we may
first truncate the frequency intensity and then use the same bound
as the truncation is removed.
-/

noncomputable section

open Set

namespace Kpz.Profile.Scatter.Cell

variable {C : Cutoff} {d a : ℕ} {j : Fin 2} {M s ε r B : ℝ}

lemma positive_scale (hm : 4 ≤ M) : 0 < M := by linarith

lemma inverse_scale (hm : 4 ≤ M) : M⁻¹ ∈ Ioc 0 (1/4) :=
  ⟨inv_pos.mpr (positive_scale hm), by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hm⟩

lemma cell_ratio (hm : 4 ≤ M) (hs : s ∈ Icc (M - 1) (2 * M + 1)) :
    s / M ∈ Icc (1/2) (5/2) :=
  ⟨(le_div_iff₀ (positive_scale hm)).mpr (by linarith [hs.1]),
    (div_le_iff₀ (positive_scale hm)).mpr (by linarith [hs.2])⟩

lemma cell_center {y z h : ℝ} (hh : h ∈ Ioc 0 (1/4))
    (hz : z ∈ Icc (1/2) (5/2)) (hy : |z - y| ≤ h) :
    y ∈ Icc (1/4) 3 := by
  obtain ⟨_, _⟩ := abs_le.mp hy
  constructor <;> linarith [hh.2, hz.1, hz.2]

lemma weight_at_ratio (C : Cutoff) (d a : ℕ) (j : Fin 2) (hm : 0 < M) (s u : ℝ) :
    widthWeight C d a j M s u =
      difference (weighted C d a j) (s/M) M⁻¹ (direction M u) / (M + |u|) ^ (4 + j.val) := by
  simpa only [mul_div_cancel₀ _ hm.ne'] using widthWeight_scale C d a j hm (s/M) u

lemma continuum_at_ratio (C : Cutoff) (hd : 1 ≤ d) (ha : 1 ≤ a) (j : Fin 2)
    (he : 0 < ε) (hr : r / ε ∈ Icc (1/4) 3) (v : ℝ) :
    continuumWeight C d j ε r v =
      limitValue (weighted C d a j) (r/ε) (direction ε v) / (ε + |v|) ^ (4 + j.val) := by
  simpa only [mul_div_cancel₀ _ he.ne'] using continuumWeight_scale C hd ha j he hr v

namespace Bounds

variable (b : Bounds (weighted C d a j) B)

include b

theorem width_bound (hm : 4 ≤ M) (s u : ℝ) :
    |widthWeight C d a j M s u| ≤ 2 * B / (M + |u|) ^ (4 + j.val) := by
  have hp := positive_scale hm
  have hv : 0 < (M + |u|) ^ (4 + j.val) := by positivity
  by_cases hs : s ∈ Icc (M - 1) (2 * M + 1)
  · rw [weight_at_ratio C d a j hp, abs_div, abs_of_pos hv]
    exact div_le_div_of_nonneg_right
      (b.difference_bound (direction_mem hp u) (cell_ratio hm hs) (inverse_scale hm)) hv.le
  rw [widthWeight_zero C d a j hp hs, abs_zero]
  have := b.positive
  positivity

theorem continuum_bound (hd : 1 ≤ d) (ha : 1 ≤ a) (he : 0 < ε) (r v : ℝ) :
    |continuumWeight C d j ε r v| ≤ B / (ε + |v|) ^ (4 + j.val) := by
  have hv : 0 < (ε + |v|) ^ (4 + j.val) := by positivity
  by_cases hr : r ∈ Icc ε (2 * ε)
  · have hy : r / ε ∈ Icc (1/4) 3 :=
      ⟨(le_div_iff₀ he).mpr (by linarith [hr.1]), (div_le_iff₀ he).mpr (by linarith [hr.2])⟩
    rw [continuum_at_ratio C hd ha j he hy, abs_div, abs_of_pos hv]
    exact div_le_div_of_nonneg_right (b.limit_bound (direction_mem he v) hy) hv.le
  rw [continuumWeight_zero C d j he hr, abs_zero]
  have := b.positive
  positivity

end Bounds

end Kpz.Profile.Scatter.Cell
