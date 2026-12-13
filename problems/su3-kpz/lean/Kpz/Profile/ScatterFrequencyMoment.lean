import Kpz.Profile.ScatterFrequencyShift

/-!
# The fifth-power bound after summing the widths

Each admissible row has a density bounded by two times the Green
constant times N³/(M+|u|)⁵. Summing over at most 3dM indices and
combining the two halves of the rapidity interval gives the
constant 12dB.
-/

noncomputable section

open Set MeasureTheory

namespace Kpz.Profile.Scatter.Cell.Frequency

variable {C : Cutoff} {d : ℕ} {M N B U A : ℝ} {f : ℝ → ℝ}

def shiftTest (d : ℕ) (M U : ℝ) (f : ℝ → ℝ) (_ : RowIndex d × Bool) (u : ℝ) :=
  f (M + |clip U u|)

lemma measurable_shiftTest (d : ℕ) (M U : ℝ) (hf : Continuous f) :
    Measurable (Function.uncurry (shiftTest d M U f)) :=
  hf.measurable.comp (measurable_const.add ((clip_measurable U).comp measurable_snd).abs)

lemma pointwise (hb : UniformBounds C d B) (hm : 4 ≤ M) (hn : 0 ≤ N)
    (i : RowIndex d) (u : ℝ) :
    |rowWeight C M N 0 1 i u| ≤ N ^ 3 * (2 * B / (M + |u|) ^ 5) := by
  rw [rowWeight, zero_mul, zero_mul, zero_add, one_mul, abs_mul, abs_of_nonneg (pow_nonneg hn 3)]
  exact mul_le_mul_of_nonneg_left
    ((hb.bound i.1 1).width_bound hm _ _) (pow_nonneg hn _)

lemma integrated_nonneg (hm : 4 ≤ M) (hu : 0 ≤ U)
    (hp : ∀ y ∈ Icc M (M + U), 0 ≤ f y) :
    0 ≤ ∫ y in M..M + U, f y / y ^ 5 :=
  intervalIntegral.integral_nonneg (le_add_of_nonneg_right hu) fun y hy =>
    div_nonneg (hp y hy) (pow_nonneg ((positive_scale hm).le.trans hy.1) 5)

lemma one_row (hb : UniformBounds C d B) (hm : 4 ≤ M) (hn : 0 ≤ N) (hu : 0 ≤ U)
    (hf : Continuous f) (hp : ∀ y ∈ Icc M (M + U), 0 ≤ f y) (i : RowIndex d) :
    (∫ u in Icc (-U) U, signedTest (rowWeight C M N 0 1) (shiftTest d M U f) i u) ≤
      4 * B * N ^ 3 * (∫ y in M..M + U, f y / y ^ 5) := by
  obtain ⟨L,hl⟩ := test_bounds f hf M hu
  have hi := signedTest_rows hb hm (measurable_shiftTest d M U hf) (fun _ => hl) N 0 1 i
  have hc := continuous_weighted (positive_scale hm) hf U
  have hg := ((continuous_shift hc).integrableOn_Icc (μ := volume)).const_mul (2 * B * N ^ 3)
  refine (setIntegral_mono_on hi.integrableOn hg measurableSet_Icc (fun u h => ?_)).trans_eq ?_
  · simp only [signedTest, shiftTest, clip_eq h]
    refine (mul_le_mul_of_nonneg_right (pointwise hb hm hn i u) (hp _ (shifted_mem M h))).trans_eq ?_
    ring
  rw [integral_const_mul, shift_integral hu hc]
  ring

theorem sum_bound (hb : UniformBounds C d B) (hm : 4 ≤ M) (hn : 0 ≤ N) (hu : 0 ≤ U)
    (ha : 12 * d * B ≤ A) (hf : Continuous f) (hp : ∀ y ∈ Icc M (M + U), 0 ≤ f y) :
    (∑' i, ∫ u in Icc (-U) U, signedTest (rowWeight C M N 0 1) (shiftTest d M U f) i u) ≤
      A * N ^ 3 * M * (∫ y in M..M + U, f y / y ^ 5) := by
  have hI := integrated_nonneg hm hu hp
  have hB := hb.one
  have hM := positive_scale hm
  let g := signedTest (rowWeight C M N 0 1) (shiftTest d M U f)
  have hz (i : RowIndex d) (hi : (i.2 : ℝ) + 1 ∉ Icc (M - 1) (2 * M + 1)) :
      (∫ u in Icc (-U) U, g i u) = 0 := by
    rw [show g i = 0 from funext (signedTest_zero C hM hi N 0 1 _)]
    simp
  refine (row_sum_le (f := fun i => ∫ u in Icc (-U) U, g i u)
    (show 1 ≤ M by linarith) (by positivity) hz (one_row hb hm hn hu hf hp)).2.trans ?_
  calc
    _ = 12 * d * B * N ^ 3 * M * (∫ y in M..M + U, f y / y ^ 5) := by ring
    _ ≤ _ := by gcongr

end Kpz.Profile.Scatter.Cell.Frequency
