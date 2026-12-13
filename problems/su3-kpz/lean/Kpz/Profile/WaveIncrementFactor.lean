import Kpz.Profile.WaveInnovationValue

/-!
# How the real momentum multiplier changes with the row

At a real rapidity the multiplier has modulus at least one.
The same lower bound controls the denominator that appears in
comparing two rows, even at zero momentum.
-/

noncomputable section

open Real

namespace Kpz.Profile.Cut

variable {W V : ℝ} {e : ℂ}


lemma real_factor_lower (hW : 1 ≤ W) (he : ‖e‖ = 1) :
    1 ≤ ‖momentumFactor W e‖ := by
  have hw : 0 ≤ W := by linarith
  have hs := norm_sub_norm_le (W:ℂ) (e * (((W-1 : ℝ):ℂ)))
  rw [norm_mul,he,one_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg hw,abs_of_nonneg (sub_nonneg.mpr hW)] at hs
  rw [show momentumFactor W e = (W:ℂ) - e * (((W-1 : ℝ):ℂ)) by
    unfold momentumFactor; push_cast; ring]
  linarith

lemma real_factor_gap (hW : 1 ≤ W) (he : ‖e‖ = 1) :
    ‖1-e‖ * W ≤ 2 * ‖momentumFactor W e‖ := by
  have h := norm_sub_le (momentumFactor W e) e
  rw [show momentumFactor W e - e = (1-e)*(W:ℂ) by unfold momentumFactor; ring,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ W),he] at h
  linarith [real_factor_lower hW he]

lemma real_factor_change (hV : 1 ≤ V) (he : ‖e‖ = 1) (W : ℝ) (b : ℂ) :
    ‖(momentumFactor W e - momentumFactor V e)*b‖ ≤
      (2*|W-V|/V)*‖momentumFactor V e*b‖ := by
  have hv : 0 < V := by linarith
  rw [norm_mul,norm_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [show momentumFactor W e - momentumFactor V e = (1-e)*(((W-V : ℝ):ℂ)) by
    unfold momentumFactor; push_cast; ring,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [div_mul_eq_mul_div,le_div_iff₀ hv]
  have h := mul_le_mul_of_nonneg_right (real_factor_gap hV he) (abs_nonneg (W-V))
  linarith

theorem real_factor_difference (hW : 1 ≤ W) (hV : 1 ≤ V) (he : ‖e‖ = 1)
    (a b : ℂ) : ‖a-b‖^2 ≤ 2 * ‖momentumFactor W e*a - momentumFactor V e*b‖^2 +
      (8*(W-V)^2/V^2)*‖momentumFactor V e*b‖^2 := by
  let x := momentumFactor W e*a - momentumFactor V e*b
  let y := (momentumFactor W e - momentumFactor V e)*b
  let u := 2*|W-V|/V*‖momentumFactor V e*b‖
  have hl : ‖a-b‖ ≤ ‖x‖+u := by
    calc
      _ ≤ ‖momentumFactor W e‖ * ‖a-b‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (real_factor_lower hW he)
      _ = ‖x-y‖ := by rw [← norm_mul]; unfold x y; congr 1; ring
      _ ≤ ‖x‖+‖y‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add le_rfl (real_factor_change hV he W b)
  refine (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans ?_
  calc
    _ ≤ 2*‖x‖^2 + 2*u^2 := by nlinarith [sq_nonneg (‖x‖-u)]
    _ = _ := by
      dsimp [u,x]
      rw [mul_pow,div_pow,mul_pow,sq_abs]
      ring

end Kpz.Profile.Cut
