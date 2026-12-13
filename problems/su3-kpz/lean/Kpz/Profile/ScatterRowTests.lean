import Kpz.Profile.WaveDensity

/-!
# Integrating bounded tests against the quantum row coefficients

The two individual Green estimates imply integrability of any signed
linear combination. Choosing the orientation by its sign preserves
measurability, and a bounded test preserves integrability.
-/

noncomputable section

open Set MeasureTheory

namespace Kpz.Profile.Scatter.Cell

variable {C : Cutoff} {d : ℕ} {M N x t B L : ℝ}
  {w : RowIndex d → ℝ → ℝ} {f : RowIndex d × Bool → ℝ → ℝ}

lemma rowWeight_measurable (C : Cutoff) (d : ℕ) (M N x t : ℝ) :
    Measurable (Function.uncurry (rowWeight (d := d) C M N x t)) :=
  ((Cut.measurable_density C 0 M).const_mul (x * N ^ 2)).add
    ((Cut.measurable_density C 1 M).const_mul (t * N ^ 3))

lemma rowWeight_integrable (hb : UniformBounds C d B) (hm : 4 ≤ M) (N x t : ℝ) :
    Integrable (Function.uncurry (rowWeight C M N x t)) (Cut.rowMeasure d) :=
  ((Cut.density_integrable hb hm 0).const_mul (x * N ^ 2)).add
    ((Cut.density_integrable hb hm 1).const_mul (t * N ^ 3))

lemma measurable_orientation (hw : Measurable (Function.uncurry w)) :
    Measurable (fun p : RowIndex d × ℝ => decide (0 ≤ w p.1 p.2)) := by
  apply measurable_to_bool
  convert measurableSet_le (measurable_const (a := (0 : ℝ))) hw using 1
  ext p
  simp [Function.uncurry]

lemma measurable_evaluation (hw : Measurable (Function.uncurry w))
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : RowIndex d × ℝ => f (p.1, decide (0 ≤ w p.1 p.2)) p.2) :=
  hf.comp ((measurable_fst.prodMk (measurable_orientation hw)).prodMk measurable_snd)

lemma signedTest_integrable (hw : Measurable (Function.uncurry w))
    (hi : Integrable (Function.uncurry w) (Cut.rowMeasure d))
    (hf : Measurable (Function.uncurry f)) (hl : ∀ i u, |f i u| ≤ L) :
    Integrable (Function.uncurry (signedTest w f)) (Cut.rowMeasure d) := by
  have hg := measurable_evaluation hw hf
  refine (hi.abs.mul_const L).mono' (hw.abs.mul hg).aestronglyMeasurable (.of_forall fun p => ?_)
  simp only [Function.uncurry, signedTest, Real.norm_eq_abs, abs_mul, abs_abs]
  exact mul_le_mul_of_nonneg_left (hl _ _) (abs_nonneg _)

lemma signedTest_rows (hb : UniformBounds C d B) (hm : 4 ≤ M)
    (hf : Measurable (Function.uncurry f)) (hl : ∀ i u, |f i u| ≤ L)
    (N x t : ℝ) (i : RowIndex d) :
    Integrable (signedTest (rowWeight C M N x t) f i) := by
  have h := signedTest_integrable (rowWeight_measurable C d M N x t)
    (rowWeight_integrable hb hm N x t) hf hl
  unfold Cut.rowMeasure at h
  exact Measure.ae_count_iff.mp h.prod_right_ae i

lemma rowWeight_zero (C : Cutoff) (hm : 0 < M) {i : RowIndex d}
    (hs : (i.2 : ℝ) + 1 ∉ Icc (M - 1) (2 * M + 1)) (N x t u : ℝ) :
    rowWeight C M N x t i u = 0 := by
  rw [rowWeight, widthWeight_zero C d _ _ hm hs, widthWeight_zero C d _ _ hm hs]
  ring

lemma signedTest_zero (C : Cutoff) (hm : 0 < M) {i : RowIndex d}
    (hs : (i.2 : ℝ) + 1 ∉ Icc (M - 1) (2 * M + 1))
    (N x t : ℝ) (f : RowIndex d × Bool → ℝ → ℝ) (u : ℝ) :
    signedTest (rowWeight C M N x t) f i u = 0 := by
  rw [signedTest, rowWeight_zero C hm hs, abs_zero, zero_mul]

end Kpz.Profile.Scatter.Cell
