import Kpz.Profile.ScatterFrequencyMarks

/-!
# The cutoff rapidity integral

The change of variable y=M+|u| turns the two halves of the rapidity
interval into the same interval of positive y. Its fifth inverse
power is the frequency bound obtained from the Green function.
-/

noncomputable section

open Set MeasureTheory

namespace Kpz.Profile.Scatter.Cell.Frequency

variable {M U : ℝ} {f : ℝ → ℝ} {u : ℝ}

lemma shifted_mem (M : ℝ) (hu : u ∈ Icc (-U) U) : M + |u| ∈ Icc M (M + U) :=
  ⟨le_add_of_nonneg_right (abs_nonneg _), add_le_add_right (abs_le.mpr hu) M⟩

lemma continuous_shift (hf : ContinuousOn f (Icc M (M + U))) :
    ContinuousOn (fun u => f (M + |u|)) (Icc (-U) U) :=
  hf.comp (continuous_const.add continuous_abs).continuousOn (fun _ hu => shifted_mem M hu)

lemma shift_integral (hu : 0 ≤ U) (hf : ContinuousOn f (Icc M (M + U))) :
    (∫ u in Icc (-U) U, f (M + |u|)) = 2 * (∫ y in M..M + U, f y) := by
  let F (v : ℝ) := f (M + |v|)
  have h₀ : ContinuousOn F (Icc (-U) U) := continuous_shift hf
  have h₁ : IntervalIntegrable F volume (-U) 0 :=
    (h₀.mono (Icc_subset_Icc_right hu)).intervalIntegrable_of_Icc (neg_nonpos.mpr hu)
  have h₂ : IntervalIntegrable F volume 0 U :=
    (h₀.mono (Icc_subset_Icc_left (neg_nonpos.mpr hu))).intervalIntegrable_of_Icc hu
  have hl : (∫ v in -U..0, F v) = ∫ v in 0..U, F v := by
    have he := intervalIntegral.integral_comp_neg (a := 0) (b := U) F
    simpa only [F, abs_neg, neg_zero] using he.symm
  have hr : (∫ v in 0..U, F v) = ∫ v in M..M + U, f v := by
    have he : (∫ v in 0..U, F v) = ∫ v in 0..U, f (M + v) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hu]
      intro v hv
      simp [F, abs_of_nonneg hv.1]
    rw [he, intervalIntegral.integral_comp_add_left f, add_zero]
  change (∫ u in Icc (-U) U, F u) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hu),
    ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂, hl, hr, two_mul]

lemma continuous_weighted (hm : 0 < M) (hf : Continuous f) (U : ℝ) :
    ContinuousOn (fun y => f y / y ^ 5) (Icc M (M + U)) :=
  hf.continuousOn.div (continuous_id.pow _).continuousOn fun _ hy =>
    pow_ne_zero 5 (hm.trans_le hy.1).ne'

lemma test_bounds (f : ℝ → ℝ) (hf : Continuous f) (M : ℝ) (hu : 0 ≤ U) :
    ∃ L : ℝ, ∀ u, |f (M + |clip U u|)| ≤ L := by
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := M) (b := M + U)).exists_bound_of_continuousOn
    (f := f) hf.continuousOn
  exact ⟨L, fun u => by rw [← Real.norm_eq_abs]; exact hL _ (shifted_mem M
    (abs_le.mp (clip_bound hu u)))⟩

end Kpz.Profile.Scatter.Cell.Frequency
