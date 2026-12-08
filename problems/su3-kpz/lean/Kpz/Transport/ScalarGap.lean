import Kpz.Transport.ScalarMeasures

/-! # The gap in the scalar charge spectrum -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Kpz.Transport.Scalar

/-- Absolute-frequency window with endpoints in units of ε. -/
def window (ε θ A : ℝ) : Set ℝ := {ω | θ * ε ≤ |ω| ∧ |ω| ≤ A * ε}

lemma measurable_window (ε θ A : ℝ) : MeasurableSet (window ε θ A) := by
  exact (measurableSet_le measurable_const measurable_abs).inter
    (measurableSet_le measurable_abs measurable_const)

lemma window_preimage_neg (ε θ A : ℝ) : (fun x : ℝ => -x) ⁻¹' window ε θ A = window ε θ A := by
  ext x; simp [window]

lemma positiveCurrent_gap {D ε L a β θ A : ℝ} (he : 0 < ε) (hL : 1 ≤ L)
    (hlo : 1 / L < θ) (hhi : A < L) (hc : ε * L ≤ D) :
    positiveCurrent D ε L a β (window ε θ A) = 0 := by
  have hLp : 0 < L := by linarith
  have hs : ε / L ∉ window ε θ A := by
    intro h; have := h.1
    rw [abs_of_pos (div_pos he hLp)] at this
    linarith [mul_lt_mul_of_pos_right hlo he, show (1 / L) * ε = ε / L by ring]
  have hcut : A * ε < ε * L := by nlinarith [mul_pos he (sub_pos.mpr hhi)]
  have hf : 16 * ε * L ^ 3 ∉ window ε θ A := by
    have h3 : L ≤ L ^ 3 := by nlinarith [sq_nonneg L, mul_nonneg (sub_nonneg.mpr hL) (sq_nonneg L)]
    intro h
    have hb := h.2
    rw [abs_of_pos (by positivity : 0 < 16 * ε * L ^ 3)] at hb
    nlinarith [mul_le_mul_of_nonneg_left h3 he.le, mul_pos he hLp]
  have disj {x y : ℝ} (hx : ε * L ≤ x) : Disjoint (window ε θ A) (Ioc x y) := by
    refine Set.disjoint_left.mpr fun w hw hi => ?_
    have := hw.2
    rw [abs_of_pos (lt_trans (lt_of_lt_of_le (mul_pos he hLp) hx) hi.1)] at this
    linarith [hi.1]
  simp [positiveCurrent, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply',
    measurable_window, hs, hf, band_null_of_disjoint (disj le_rfl),
    band_null_of_disjoint (disj hc), Set.indicator_of_notMem]

theorem scale_gap {D ε L a β θ A : ℝ} (he : 0 < ε) (hL : 1 ≤ L)
    (hlo : 1 / L < θ) (hhi : A < L) (hc : ε * L ≤ D) :
    charge D (current D ε L a β) (window ε θ A) = 0 := by
  apply withDensity_absolutelyContinuous
  rw [current, symm_apply _ (measurable_window ..), window_preimage_neg,
    positiveCurrent_gap he hL hlo hhi hc, add_zero]

theorem eventually_scale_gap {ι : Type*} {l : Filter ι} {D ε L a β : ι → ℝ}
    (hL : Tendsto L l atTop) (he : ∀ᶠ k in l, 0 < ε k)
    (hc : ∀ᶠ k in l, ε k * L k ≤ D k) {θ A : ℝ} (hθ : 0 < θ) :
    ∀ᶠ k in l, charge (D k) (current (D k) (ε k) (L k) (a k) (β k))
      (window (ε k) θ A) = 0 := by
  filter_upwards [he, hc, hL.eventually_ge_atTop 1, hL.eventually_gt_atTop (1 / θ),
    hL.eventually_gt_atTop A] with k he hc h1 hθk hAk
  apply scale_gap he h1 _ hAk hc
  exact (div_lt_iff₀ (by linarith : 0 < L k)).mpr
    (by linarith [(div_lt_iff₀ hθ).mp hθk])

end Kpz.Transport.Scalar
