import Kpz.LaxFamily.Floor
import Kpz.LaxFamily.FloorKDefs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The floor constant in terms of the wavevector

`lfFloorLowerK`: the second inequality of eq:lf-floor in the form
`b|k|^{3/2} - Ck²`, from `lfFloorLower` (the same bound in terms of `D`) and
`|k| - |k|³/24 ≤ D_k = 2|sin(k/2)| ≤ |k|` (`Real.sin_gt_sub_cube`, `Real.sin_le`).
-/

noncomputable section

namespace Kpz.LaxFamily

/-- `D_k = 2 sin(|k|/2)` for `|k| ≤ 1`. -/
lemma two_abs_sin_half {k : ℝ} (hk : |k| ≤ 1) : 2 * |Real.sin (k / 2)| = 2 * Real.sin (|k| / 2) := by
  have hpi := Real.two_le_pi
  have hs : 0 ≤ Real.sin (|k| / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  rcases le_or_gt 0 k with h | h
  · rw [abs_of_nonneg h] at hs ⊢
    rw [abs_of_nonneg hs]
  · rw [abs_of_neg h] at hs ⊢
    rw [show -k / 2 = -(k / 2) by ring, Real.sin_neg] at hs ⊢
    rw [abs_of_nonpos (by linarith)]

/-- **eq:lf-floor, second inequality, in terms of `k`**. -/
theorem lfFloorLowerK : LfFloorLowerK := by
  intro κ σ Γ C W γ hκ hσ hΓ hR
  obtain ⟨D₀, hD₀, C', hmain⟩ := lfFloorLower κ σ Γ C W γ hκ hσ hΓ hR
  have hb0 : 0 ≤ (2 / 3 : ℝ) ^ ((3 : ℝ) / 2) * Γ * Real.sqrt κ / σ ^ 2 := by positivity
  refine ⟨min D₀ 1, lt_min hD₀ one_pos,
    max C' 0 + (2 / 3 : ℝ) ^ ((3 : ℝ) / 2) * Γ * Real.sqrt κ / σ ^ 2 / 12, fun k hk hk0 => ?_⟩
  generalize hb : (2 / 3 : ℝ) ^ ((3 : ℝ) / 2) * Γ * Real.sqrt κ / σ ^ 2 = b at hb0 ⊢
  have hx0 : 0 < |k| := abs_pos.mpr hk
  have hx1 : |k| ≤ 1 := hk0.trans (min_le_right _ _)
  have hxD : |k| ≤ D₀ := hk0.trans (min_le_left _ _)
  rw [two_abs_sin_half hx1, ← sq_abs k]
  generalize |k| = x at hx0 hx1 hxD ⊢
  -- `x - x³/24 ≤ D ≤ x`
  have hup : 2 * Real.sin (x / 2) ≤ x := by
    have := Real.sin_le (show 0 ≤ x / 2 by positivity); linarith
  have hlow : x * (1 - x ^ 2 / 24) ≤ 2 * Real.sin (x / 2) := by
    have := Real.sin_gt_sub_cube (show 0 < x / 2 by positivity); nlinarith
  have hy0 : 0 < 1 - x ^ 2 / 24 := by nlinarith
  have hDpos : 0 < 2 * Real.sin (x / 2) := lt_of_lt_of_le (by positivity) hlow
  obtain ⟨s, hs, u, hsu⟩ := hmain (2 * Real.sin (x / 2)) hDpos (hup.trans hxD)
  refine ⟨s, hs, u, le_trans ?_ hsu⟩
  generalize 2 * Real.sin (x / 2) = D at hup hlow hDpos ⊢
  -- `D^{3/2} ≥ x^{3/2} (1 - x²/24)²`
  have h1 : (x * (1 - x ^ 2 / 24)) ^ ((3 : ℝ) / 2) ≤ D ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) hlow (by norm_num)
  rw [Real.mul_rpow hx0.le hy0.le] at h1
  have h3 : (1 - x ^ 2 / 24) ^ (2 : ℝ) ≤ (1 - x ^ 2 / 24) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hy0 (by nlinarith) (by norm_num)
  rw [Real.rpow_two] at h3
  have hA0 : 0 ≤ x ^ ((3 : ℝ) / 2) := by positivity
  have hA1 : x ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hx0.le hx1 (by norm_num)
  have hP : x ^ ((3 : ℝ) / 2) * (1 - x ^ 2 / 24) ^ 2 ≤ D ^ ((3 : ℝ) / 2) :=
    le_trans (mul_le_mul_of_nonneg_left h3 hA0) h1
  have hsq : x ^ ((3 : ℝ) / 2) * (1 - x ^ 2 / 12) ≤ x ^ ((3 : ℝ) / 2) * (1 - x ^ 2 / 24) ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hA0
  have hD2 : C' * D ^ 2 ≤ max C' 0 * x ^ 2 := by
    have hDD : D ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hDpos.le hup 2
    calc C' * D ^ 2 ≤ max C' 0 * D ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C' 0 * x ^ 2 := mul_le_mul_of_nonneg_left hDD (le_max_right _ _)
  have hbP : b * (x ^ ((3 : ℝ) / 2) - x ^ 2 / 12) ≤ b * D ^ ((3 : ℝ) / 2) := by
    apply mul_le_mul_of_nonneg_left _ hb0
    nlinarith
  rw [hb]
  nlinarith
