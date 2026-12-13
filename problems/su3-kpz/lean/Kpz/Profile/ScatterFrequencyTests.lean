import Kpz.Profile.ScatterFrequencyMarks

/-!
# The frequency measure acts by the signed row integral

Testing a retained mark gives the original row and rapidity because
the clipped coordinates agree with them on the support. The countable
integral over heights and widths is a finite sum.
-/

noncomputable section

open Set MeasureTheory

namespace Kpz.Profile.Scatter.Cell.Frequency

variable {C : Cutoff} {d : ℕ} {M N B U L : ℝ} {f : RowIndex d × Bool → ℝ → ℝ}

def evaluate (C : Cutoff) (M N U : ℝ) (f : RowIndex d × Bool → ℝ → ℝ) (p : Point d) :=
  f (index C M N p) (clip U p.2)

lemma measurable_evaluate (C : Cutoff) (M N U : ℝ) (hf : Measurable (Function.uncurry f)) :
    Measurable (evaluate C M N U f) :=
  hf.comp ((index_measurable C d M N).prodMk ((clip_measurable U).comp measurable_snd))

lemma test_eq (hm : 4 ≤ M) (f : RowIndex d × Bool → ℝ → ℝ) (p : Point d) :
    rate C d M N U p * evaluate C M N U f p =
    (strip d U).indicator (Function.uncurry (signedTest (rowWeight C M N 0 1) f)) p := by
  have he : (strip d U).indicator (Function.uncurry (signedTest (rowWeight C M N 0 1) f)) p =
      rate C d M N U p * f (p.1, decide (0 ≤ rowWeight C M N 0 1 p.1 p.2)) p.2 := by
    by_cases h : p ∈ strip d U <;> simp [Function.uncurry, signedTest, rate, h]
  rw [he]
  by_cases h : rate C d M N U p = 0
  · rw [h, zero_mul, zero_mul]
  obtain ⟨hv, hi⟩ := on_support hm h
  rw [evaluate, hv, index, hi]

theorem tests [NeZero (d - 1)] (hb : UniformBounds C d B) (hm : 4 ≤ M)
    (N U : ℝ) :
    let ρ := (rate_density hb hm N U).law
    SamplesRows (rowWeight (d := d) C M N 0 1) (volume.restrict (Icc (-U) U))
      (fun g => (ρ.mass : ℝ) * ∫ p, g (index C M N p.1) (clip U p.1.2)
        ∂(ρ.normalize : Measure (Mark d))) := by
  dsimp only
  intro f hf hL
  obtain ⟨L,hl⟩ := hL
  let h := rate_density hb hm N U
  let g := signedTest (rowWeight C M N 0 1) f
  let F := (strip d U).indicator (Function.uncurry g)
  have gi : Integrable F (Cut.rowMeasure d) :=
    (signedTest_integrable (rowWeight_measurable C d M N 0 1)
      (rowWeight_integrable hb hm N 0 1) hf hl).indicator (strip_measurable d U)
  have he : (h.law.mass : ℝ) * (∫ p, evaluate C M N U f p.1
      ∂(h.law.normalize : Measure (Mark d))) =
      ∑' i, ∫ u in Icc (-U) U, g i u := by
    rw [mass_normalize_integral,
      h.integral _ (measurable_evaluate C M N U hf) (fun _ => hl _ _)]
    have e : (fun p => rate C d M N U p * evaluate C M N U f p) = F :=
      funext (test_eq hm f)
    rw [e, Cut.row_integral gi]
    refine tsum_congr fun i => ?_
    have u : (fun v => F (i,v)) = (Icc (-U) U).indicator (g i) := rfl
    rw [u, integral_indicator measurableSet_Icc]
  refine ⟨fun i => (signedTest_rows hb hm hf hl N 0 1 i).integrableOn, ?_⟩
  have hz (i : RowIndex d) (hi : (i.2 : ℝ) + 1 ∉ Icc (M - 1) (2 * M + 1)) :
      (∫ u in Icc (-U) U, g i u) = 0 := by
    rw [show g i = 0 from funext (signedTest_zero C (positive_scale hm) hi N 0 1 f)]
    simp
  have hs := (row_sum (f := fun i => ∫ u in Icc (-U) U, g i u)
    (show 1 ≤ M by linarith) hz).summable.hasSum
  exact (congrArg (HasSum (fun i => ∫ u in Icc (-U) U, g i u)) he.symm).mp hs

end Kpz.Profile.Scatter.Cell.Frequency
