module

public import Kpz.Profile.WavePainlevePosSlope
public import Kpz.Profile.WavePainleveWeight

/-!
# Positivity of the weight in the spatial curvature formula

The increasing logarithmic slope bounds both successive right tails.
These estimates work for every power of the distribution function
between zero and one, including the two profiles being compared.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Kpz.Profile.Painleve

open HastingsMcLeod

variable {q v H F S : ℝ → ℝ} {β s : ℝ} (hq : HastingsMcLeod q v) (hF : Weight q β H F)

include hq hF

theorem Weight.bound_H (s : ℝ) :
    2 * logSlope q v s * H s ≤ β * q s ^ 2 := by
  have ht := ((hq.vanishes_right.pow 2).const_mul β).sub
    (hF.logLimit.const_mul (2 * logSlope q v s))
  rw [zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero, sub_zero] at ht
  apply sub_nonneg.mp
  apply right_limit ht
  intro t ht'
  refine ⟨_,(((hq.first t).pow 2).const_mul β).sub
    ((hF.first t).const_mul (2 * logSlope q v s)),?_⟩
  rw [show v t = -(logSlope q v t * q t) by simp [hq.logSlope_mul t]]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right (hq.logSlope_monotone ht')
    (mul_nonneg hF.range.1 (sq_nonneg (q t)))]

theorem Weight.bound_F (s : ℝ) :
    4 * logSlope q v s ^ 2 * (1-F s) ≤ β * q s ^ 2 := by
  have ht := ((hq.vanishes_right.pow 2).const_mul β).sub
    ((hF.normal.const_sub 1).const_mul (4 * logSlope q v s ^ 2))
  rw [zero_pow (by decide : 2 ≠ 0), sub_self, mul_zero, mul_zero, sub_zero] at ht
  apply sub_nonneg.mp
  apply right_limit ht
  intro t ht'
  refine ⟨_,(((hq.first t).pow 2).const_mul β).sub
    (((hF.second t).const_sub 1).const_mul (4 * logSlope q v s ^ 2)),?_⟩
  have he := mul_le_mul_of_nonneg_left (Weight.bound_H hq hF t) (hq.logSlope_nonneg t)
  have hl := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hq.logSlope_nonneg s) (hq.logSlope_monotone ht') 2) (hF.positive t)
  have hu := mul_le_mul_of_nonneg_left (hF.unit t)
    (mul_nonneg (sq_nonneg (logSlope q v s)) (hF.positive t))
  rw [show v t = -(logSlope q v t * q t) by simp [hq.logSlope_mul t]]
  norm_num
  linarith only [he,hl,hu]

theorem curvatureWeight_pos (hs : 0 ≤ S s) :
    0 < curvatureWeight β q v H F S s := by
  have hh : q s ^ 2 ≤ (4-β) * q s ^ 2 + H s ^ 2 + 4 * (v s / q s) * H s := by
    have he := Weight.bound_H hq hF s
    unfold logSlope at he
    linarith only [he,sq_nonneg (H s),mul_le_mul_of_nonneg_right hF.range.2 (sq_nonneg (q s))]
  have hl : (q s ^ 2 + 4*s) * (1-F s) < q s ^ 2 := by
    rcases (hF.unit s).eq_or_lt with hf|hf
    · simpa [hf] using sq_pos_of_pos (hq.positive s)
    have he : q s ^ 2 + 4*s < 4 * logSlope q v s ^ 2 := by
      linarith only [hq.logSlope_bound s,sq_pos_of_pos (hq.positive s)]
    exact (mul_lt_mul_of_pos_right he (sub_pos.mpr hf)).trans_le
      ((Weight.bound_F hq hF s).trans (mul_le_of_le_one_left (sq_nonneg _) hF.range.2))
  unfold curvatureWeight
  linarith only [hs,hl,mul_le_mul_of_nonneg_left hh (hF.nonneg s)]

end Kpz.Profile.Painleve
