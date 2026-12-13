module

public import Quench.Response.Integral
public import Mathlib.Tactic.GCongr

/-!
# Positive spectra supported on a cone

The two nonnegative coordinates are the right and left null energies. The excitation
threshold is built into the domain. Only the product of two second-order resolvents
has to be integrable. We work with the original, possibly infinite, spectral measure.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Metric Complex
open scoped NNReal

namespace Quench

/-- Coordinates are (h+p)/2 and (h-p)/2 in the frame moving with the drift. -/
abbrev Cone := ℝ≥0 × ℝ≥0

/-- A single exponential filter in a null coordinate. -/
def res (z : ℂ) (a : ℝ≥0) : ℂ := (z + ↑(a : ℝ))⁻¹

/-- A convenient bound on two filtered insertions. -/
def weight (p : Cone) : ℝ :=
  ((1 + (p.1 : ℝ))⁻¹ * (1 + (p.2 : ℝ))⁻¹) ^ 2

/-- The spacelike probes use an extra factor of each null distance. Their Laplace
transforms therefore contain the squares of the two resolvents. -/
def probe (z w : ℂ) (p : Cone) : ℂ := (res z p.1 * res w p.2) ^ 2

def reading (μ : Measure Cone) (z w : ℂ) : ℂ := ∫ p, probe z w p ∂μ

/-- The integral of the commutator against each of these spacelike probes vanishes. -/
def Front (μ : Measure Cone) : Prop :=
  ∀ (d : ℝ), 0 < d → ∀ z : ℂ, z.re = 0 → z ≠ 0 →
    reading μ z (d / z) = reading μ (-z) (d / -z)

theorem probe_measurable (z w : ℂ) : Measurable (probe z w) := by
  unfold probe res
  fun_prop

theorem weight_pos (p : Cone) : 0 < weight p := by
  unfold weight
  positivity

/-- In the closed right half-plane neither summand can decrease the norm. -/
theorem denom_bound {z : ℂ} (hr : 0 ≤ z.re) (a : ℝ≥0) :
    ‖z‖ ≤ ‖z + ↑(a : ℝ)‖ ∧ (a : ℝ) ≤ ‖z + ↑(a : ℝ)‖ := by
  constructor
  · refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
    nlinarith [a.coe_nonneg]
  · refine le_trans ?_ (Complex.re_le_norm _)
    simpa using hr

theorem denom_ne_zero {z : ℂ} (hr : 0 ≤ z.re) (hz : z ≠ 0) (a : ℝ≥0) :
    z + ↑(a : ℝ) ≠ 0 :=
  norm_pos_iff.mp ((norm_pos_iff.mpr hz).trans_le (denom_bound hr a).1)

theorem res_small {z : ℂ} (hr : 0 ≤ z.re) (hz : z ≠ 0) (a : ℝ≥0) :
    ‖res z a‖ ≤ ‖z‖⁻¹ := by
  rw [res, norm_inv]
  exact inv_anti₀ (norm_pos_iff.mpr hz) (denom_bound hr a).1

theorem res_bound {z : ℂ} (hr : 0 ≤ z.re) (hz : z ≠ 0) (a : ℝ≥0) :
    ‖res z a‖ ≤ (1 + ‖z‖⁻¹) * (1 + (a : ℝ))⁻¹ := by
  have hu := norm_pos_iff.mpr hz
  have hp := norm_pos_iff.mpr (denom_ne_zero hr hz a)
  rw [res, norm_inv]
  have hk := (one_le_div hu).mpr (denom_bound hr a).1
  rw [div_eq_mul_inv] at hk
  have ha : 0 < 1 + (a : ℝ) := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ ha, inv_mul_le_iff₀ hp]
  nlinarith [(denom_bound hr a).2]

/-- The bound persists with a common factor in a neighbourhood of any nonzero
imaginary point. This will give continuation to both sides of the imaginary axis. -/
theorem local_res_bound {z : ℂ} (hr : 0 ≤ z.re) (hz : z ≠ 0) :
    ∀ᶠ w in 𝓝 z, ∀ a : ℝ≥0, w + ((a : ℝ) : ℂ) ≠ 0 ∧
      ‖res w a‖ ≤ (2 * (1 + ‖z‖⁻¹)) * (1 + (a : ℝ))⁻¹ := by
  filter_upwards [ball_mem_nhds z (half_pos (norm_pos_iff.mpr hz))] with w hw
  intro a
  have h1 := mem_ball.mp hw
  rw [dist_eq_norm] at h1
  have h2 := norm_sub_norm_le (z + ↑(a : ℝ)) (w + ↑(a : ℝ))
  rw [add_sub_add_right_eq_sub, norm_sub_rev] at h2
  have hp : ‖z + ↑(a : ℝ)‖ < 2 * ‖w + ↑(a : ℝ)‖ := by
    linarith [(denom_bound hr a).1]
  have hw' : 0 < ‖w + ↑(a : ℝ)‖ := by linarith [norm_nonneg (z + ↑(a : ℝ))]
  refine ⟨norm_pos_iff.mp hw', ?_⟩
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (res_bound hr hz a) (by norm_num : (0:ℝ) ≤ 2))
  simp only [res, norm_inv]
  rw [← div_eq_mul_inv, le_div_iff₀ (norm_pos_iff.mpr (denom_ne_zero hr hz a)),
    inv_mul_le_iff₀ hw']
  linarith

theorem right_second {z : ℂ} (hr : 0 ≤ z.re) {d : ℝ} (hd : 0 < d) :
    0 ≤ ((d : ℂ) / z).re := by
  rw [div_eq_mul_inv, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, inv_re]
  exact mul_nonneg hd.le (div_nonneg hr (normSq_nonneg _))

theorem right_second_ne {z : ℂ} (hz : z ≠ 0) {d : ℝ} (hd : 0 < d) :
    (d : ℂ) / z ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr hd.ne') hz

theorem probe_bound {z w : ℂ} {p : Cone} {A B : ℝ}
    (ha : ‖res z p.1‖ ≤ A * (1 + (p.1 : ℝ))⁻¹)
    (hb : ‖res w p.2‖ ≤ B * (1 + (p.2 : ℝ))⁻¹) :
    ‖probe z w p‖ ≤ (A * B) ^ 2 * weight p := by
  rw [probe, norm_pow, norm_mul]
  have hs := mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)
  refine (pow_le_pow_left₀ (by positivity) hs 2).trans_eq ?_
  unfold weight
  ring

/-- The excitation threshold gives the holomorphic continuation used in the
reflection argument. -/
theorem analytic_reading {μ : Measure Cone} (hμ : Integrable weight μ)
    {d : ℝ} (hd : 0 < d) {z : ℂ} (hr : 0 ≤ z.re) (hz : z ≠ 0) :
    AnalyticAt ℂ (fun t : ℂ => reading μ t (d / t)) z := by
  let A := 2 * (1 + ‖z‖⁻¹)
  let B := 2 * (1 + ‖(d : ℂ) / z‖⁻¹)
  have hc : ContinuousAt (fun x : ℂ => (d : ℂ) / x) z :=
    continuousAt_const.div continuousAt_id hz
  refine analytic_integral (F := fun t p => probe t (d / t) p)
    (fun _ => (probe_measurable _ _).aestronglyMeasurable)
    (hμ.const_mul ((A * B) ^ 2)) ?_
  filter_upwards [local_res_bound hr hz, hc.eventually
    (local_res_bound (right_second hr hd) (right_second_ne hz hd)), eventually_ne_nhds hz]
      with w ha hb hw
  intro p
  refine ⟨?_, probe_bound (ha p.1).2 (hb p.2).2⟩
  dsimp [probe, res]
  have h₁ := (ha p.1).1
  have h₂ : (d : ℂ) / w + ↑(p.2 : ℝ) ≠ 0 := (hb p.2).1
  fun_prop (disch := assumption)


theorem probe_uniform {w : ℂ} (hr : 0 ≤ w.re) (hw : w ≠ 0)
    {d : ℝ} (hd : 0 < d) (p : Cone) : ‖probe w (d / w) p‖ ≤ (d⁻¹) ^ 2 := by
  rw [probe, norm_pow, norm_mul]
  have h := mul_le_mul (res_small hr hw p.1)
    (res_small (right_second hr hd) (right_second_ne hw hd) p.2)
    (norm_nonneg _) (by positivity)
  rw [norm_div, Complex.norm_of_nonneg hd.le, inv_div,
    ← mul_div_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw), one_div] at h
  exact pow_le_pow_left₀ (by positivity) h _

theorem weighted_probe {w z : ℂ} (hr : 0 ≤ w.re) (hw : w ≠ 0)
    {d : ℝ} (hd : 0 < d) (hz : ‖z‖ ≤ 1) (ha : ‖z‖ ≤ ‖w‖) (hb : ‖z‖ * ‖w‖ ≤ 1)
    (p : Cone) :
    ‖z ^ 2 * probe w (d / w) p‖ ≤ (2 * (1 + d⁻¹)) ^ 2 * weight p := by
  rw [norm_mul, norm_pow]
  have h := probe_bound (res_bound hr hw p.1)
    (res_bound (right_second hr hd) (right_second_ne hw hd) p.2)
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  rw [← mul_assoc, ← mul_pow, norm_div, Complex.norm_of_nonneg hd.le, inv_div]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (weight_pos p).le
  have hp := norm_pos_iff.mpr hw
  have hd' := inv_pos.mpr hd
  have h1 : ‖z‖ * ‖w‖⁻¹ ≤ 1 := by rwa [← div_eq_mul_inv, div_le_one hp]
  have h2 := mul_le_mul_of_nonneg_right hb hd'.le
  have h3 := mul_le_mul_of_nonneg_right hz hd'.le
  rw [div_eq_mul_inv]
  calc
    _ = ‖z‖ + ‖z‖ * ‖w‖⁻¹ + ‖z‖ * ‖w‖ * d⁻¹ + ‖z‖ * d⁻¹ := by
      field_simp
      ring
    _ ≤ _ := by linarith

private theorem reading_end {μ : Measure Cone} (hμ : Integrable weight μ)
    {d : ℝ} (hd : 0 < d) (g : ℂ → ℂ)
    (hg : ∀ᶠ z in 𝓝[≠] (0 : ℂ), 0 ≤ (g z).re ∧ g z ≠ 0 ∧
      ‖z‖ ≤ ‖g z‖ ∧ ‖z‖ * ‖g z‖ ≤ 1) :
    Tendsto (fun z => z ^ 2 * reading μ (g z) (d / g z)) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  let f (z : ℂ) (p : Cone) := z ^ 2 * probe (g z) (d / g z) p
  have lim : Tendsto (fun z => ∫ p, f z p ∂μ) (𝓝[≠] (0 : ℂ))
      (𝓝 (∫ _ : Cone, (0 : ℂ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := f)
      (f := fun _ => (0 : ℂ)) _ ?_ ?_ (hμ.const_mul ((2 * (1 + d⁻¹)) ^ 2)) ?_
    · exact Eventually.of_forall fun z =>
        ((probe_measurable _ _).aestronglyMeasurable.const_mul _)
    · filter_upwards [hg, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with z h hz
      exact ae_of_all μ (weighted_probe h.1 h.2.1
        hd (by simpa [mem_ball] using le_of_lt (mem_ball.mp hz)) h.2.2.1 h.2.2.2)
    · refine ae_of_all μ fun p => tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (g := fun z : ℂ => ‖z‖ ^ 2 * (d⁻¹) ^ 2) ?_ ?_
      · filter_upwards [hg] with z hz
        dsimp only [f]
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (probe_uniform hz.1 hz.2.1 hd p) (sq_nonneg _)
      · have ht : Continuous (fun z : ℂ => ‖z‖ ^ 2 * (d⁻¹) ^ 2) := by fun_prop
        simpa using ((ht.tendsto 0).mono_left (nhdsWithin_le_nhds
          (s := ({0} : Set ℂ)ᶜ)))
  simpa only [f, integral_const_mul, integral_zero, reading] using lim

/-- **Boost invariance of filtered readings.** A spectral lower bound and the spacelike
front suffice. No shape, velocity symmetry or scaling exponent is required. -/
theorem boost_reading {μ : Measure Cone} (hμ : Integrable weight μ) (hf : Front μ)
    {d : ℝ} (hd : 0 < d) {z w : ℂ}
    (zr : 0 ≤ z.re) (wr : 0 ≤ w.re) (hz : z ≠ 0) (hw : w ≠ 0) :
    reading μ z (d / z) = reading μ w (d / w) := by
  refine reflection_rigidity (F := fun t : ℂ => reading μ t (d / t))
    (fun _ hr ht => analytic_reading hμ hd hr ht) (hf d hd) ?_ ?_ zr wr hz hw
  · apply reading_end hμ hd rightArg
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with t hn ht
    refine ⟨rightArg_re t, rightArg_ne hn, by simp, ?_⟩
    have hh : ‖t‖ < 1 := by simpa using mem_ball.mp ht
    rw [norm_rightArg]
    nlinarith [norm_nonneg t]
  · apply reading_end hμ hd (fun t : ℂ => rightArg t⁻¹)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with t hn ht
    have hn' : t ≠ 0 := hn
    have hh : ‖t‖ < 1 := by simpa using mem_ball.mp ht
    have hp := norm_pos_iff.mpr hn'
    refine ⟨rightArg_re _, rightArg_ne (inv_ne_zero hn'), ?_, ?_⟩
    · rw [norm_rightArg, norm_inv, ← one_div, le_div_iff₀ hp]
      nlinarith
    · rw [norm_rightArg, norm_inv, mul_inv_cancel₀ hp.ne']

end Quench
end
