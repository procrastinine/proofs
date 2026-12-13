module

public import Quench.Response.Spacelike

/-!
# Returning from the spectrum to the spacelike front

A boost-invariant measure gives a real value on every spacelike product test. To prove
this, rotate the two Laplace arguments inversely. The packet transform extends
holomorphically, and two integrations by parts give uniform decay up to the imaginary
axis. The boundary values are therefore actual integrals of the packet transforms.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex Metric
open scoped NNReal ComplexConjugate ContDiff

namespace Quench

def packetLaplace (f : ℝ → ℝ) (z : ℂ) := ∫ r : ℝ, exp (-z * r) * (f r : ℂ)

variable {f g : ℝ → ℝ} {μ : Measure Cone}

theorem NullTest.derivative (hf : NullTest f) : NullTest (deriv f) :=
  ⟨(contDiff_infty_iff_deriv.mp hf.smooth).2, hf.compact.deriv,
    tsupport_deriv_subset.trans hf.positive⟩

theorem NullTest.packet_analytic (hf : NullTest f) (z : ℂ) :
    AnalyticAt ℂ (packetLaplace f) z := by
  have hf' := hf.smooth.continuous
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z 1).prod hf.compact.isCompact).exists_bound_of_continuousOn
    (f := fun p : ℂ × ℝ => exp (-p.1 * p.2)) (by fun_prop)
  refine analytic_integral (F := fun (w : ℂ) (r : ℝ) => exp (-w * r) * (f r : ℂ))
    (fun _ => by fun_prop) ((hf'.integrable_of_hasCompactSupport hf.compact).norm.const_mul C) ?_
  filter_upwards [closedBall_mem_nhds z one_pos] with w hw
  intro r
  refine ⟨by fun_prop, ?_⟩
  by_cases hr : f r = 0
  · simp [hr]
  rw [norm_mul, norm_real]
  exact mul_le_mul_of_nonneg_right (hC (w,r) ⟨hw, subset_closure hr⟩) (norm_nonneg _)

theorem NullTest.packet_by_parts (hf : NullTest f) (z : ℂ) :
    packetLaplace (deriv f) z = z * packetLaplace f z := by
  let u := fun r : ℝ => exp (-z * r)
  let v := fun r : ℝ => (f r : ℂ)
  let u' := fun r : ℝ => -z * u r
  let v' := fun r : ℝ => ((deriv f r : ℝ) : ℂ)
  have hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x := by
    intro x _
    have hd := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-z)).cexp
    simpa only [u, u', ofRealCLM_apply, ofReal_one, mul_one, mul_comm (-z) (exp _)] using hd
  have hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x :=
    fun x _ => ((contDiff_infty_iff_deriv.mp hf.smooth).1 x).hasDerivAt.ofReal_comp
  have huc : Continuous u := by unfold u; fun_prop
  have hvcc : HasCompactSupport v := hf.compact.comp_left (g := Complex.ofReal) ofReal_zero
  have hv'cc : HasCompactSupport v' :=
    hf.derivative.compact.comp_left (g := Complex.ofReal) ofReal_zero
  have hi : Integrable (u * v') volume :=
    (huc.mul (continuous_ofReal.comp hf.derivative.smooth.continuous)).integrable_of_hasCompactSupport
      hv'cc.mul_left
  have hj : Integrable (u' * v) volume :=
    ((continuous_const.mul huc).mul
      (continuous_ofReal.comp hf.smooth.continuous)).integrable_of_hasCompactSupport hvcc.mul_left
  have hc : HasCompactSupport (u * v) := hvcc.mul_left
  have h := integral_mul_deriv_eq_deriv_mul hu hv hi hj
    (hc.is_zero_at_infty.mono_left atBot_le_cocompact)
    (hc.is_zero_at_infty.mono_left atTop_le_cocompact)
  simpa only [u', mul_assoc, integral_const_mul, sub_zero, zero_sub, neg_mul, integral_neg, neg_neg,
    packetLaplace, v', v, u] using h

theorem NullTest.packet_norm (hf : NullTest f) {z : ℂ} (hr : 0 ≤ z.re) :
    ‖packetLaplace f z‖ ≤ ∫ r, ‖f r‖ := by
  apply norm_integral_le_of_norm_le (hf.smooth.continuous.integrable_of_hasCompactSupport hf.compact).norm
  refine ae_of_all _ fun r => ?_
  by_cases hr' : f r = 0
  · simp [hr']
  have hp : 0 < r := hf.positive (subset_closure hr')
  have hn : ‖exp (-z * r)‖ ≤ 1 := by
    rw [norm_exp, mul_re, neg_re, ofReal_im, ofReal_re, mul_zero, sub_zero,
      Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hp.le
  rw [norm_mul, norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) hn

theorem NullTest.packet_norm_decay (hf : NullTest f) {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.re → δ ≤ ‖z‖ → ∀ a : ℝ≥0,
      ‖packetLaplace f (z * a)‖ ≤ C * ((1 + (a : ℝ))⁻¹) ^ 2 := by
  let C := ∫ r, ‖f r‖
  let D := ∫ r, ‖deriv (deriv f) r‖
  refine ⟨2 * (C + D / δ ^ 2), ?_⟩
  intro z hr hz a
  have hp : 0 ≤ (z * (a : ℂ)).re := by
    rw [show (a : ℂ) = ((a : ℝ) : ℂ) from rfl, mul_re, ofReal_re, ofReal_im, mul_zero,
      sub_zero]
    exact mul_nonneg hr a.coe_nonneg
  have h0 := hf.packet_norm hp
  have h2 := hf.derivative.derivative.packet_norm hp
  rw [hf.derivative.packet_by_parts, hf.packet_by_parts, norm_mul, norm_mul (z * (a : ℂ)),
    norm_mul z, show ‖(a : ℂ)‖ = (a : ℝ) from Complex.norm_of_nonneg a.coe_nonneg] at h2
  let B := ‖packetLaplace f (z * a)‖
  have hB : 0 ≤ B := norm_nonneg _
  have h3 : (a : ℝ) ^ 2 * B ≤ D / δ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hd)]
    calc
      _ ≤ (a : ℝ) ^ 2 * B * ‖z‖ ^ 2 := by gcongr
      _ = ‖z‖ * ↑a * (‖z‖ * ↑a * B) := by ring
      _ ≤ D := h2
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ B * (2 * (1 + (a : ℝ) ^ 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (1 - (a : ℝ))]) hB
    _ ≤ _ := by
      change B ≤ C at h0
      nlinarith

/-- The two arguments run along inverse rays, so they rotate in opposite directions. -/
def rotated (f g : ℝ → ℝ) (z : ℂ) (p : Cone) : ℂ :=
  packetLaplace f (z * ↑(p.1 : ℝ)) * packetLaplace g (z⁻¹ * ↑(p.2 : ℝ))

theorem rotated_continuous (hf : NullTest f) (hg : NullTest g) (z : ℂ) :
    Continuous (rotated f g z) := by
  have hF : Continuous (packetLaplace f) := continuous_iff_continuousAt.mpr
    fun w => (hf.packet_analytic w).continuousAt
  have hG : Continuous (packetLaplace g) := continuous_iff_continuousAt.mpr
    fun w => (hg.packet_analytic w).continuousAt
  unfold rotated
  fun_prop

theorem rotated_analytic (hf : NullTest f) (hg : NullTest g) {z : ℂ} (hz : z ≠ 0) (p : Cone) :
    AnalyticAt ℂ (fun w => rotated f g w p) z := by
  apply AnalyticAt.fun_mul
  · exact (hf.packet_analytic _).comp (f := fun w : ℂ => w * ↑(p.1 : ℝ))
      (AnalyticAt.fun_mul (f := id) (g := fun _ => ((p.1 : ℝ) : ℂ)) analyticAt_id analyticAt_const)
  · exact (hg.packet_analytic _).comp (f := fun w : ℂ => w⁻¹ * ↑(p.2 : ℝ))
      (AnalyticAt.fun_mul (f := fun w : ℂ => w⁻¹) (g := fun _ => ((p.2 : ℝ) : ℂ))
        (analyticAt_id.inv hz) analyticAt_const)

theorem rotated_bound (hf : NullTest f) (hg : NullTest g) {z : ℂ} (hz : z ≠ 0) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 z, 0 ≤ w.re → ∀ p, ‖rotated f g w p‖ ≤ C * weight p := by
  have hp := norm_pos_iff.mpr hz
  have hq := norm_pos_iff.mpr (inv_ne_zero hz)
  obtain ⟨A, hA⟩ := hf.packet_norm_decay (half_pos hp)
  obtain ⟨B, hB⟩ := hg.packet_norm_decay (half_pos hq)
  refine ⟨A * B, ?_⟩
  have h₁ : ∀ᶠ w in 𝓝 z, ‖z‖ / 2 < ‖w‖ :=
    (continuous_norm.tendsto z).eventually (lt_mem_nhds (half_lt_self hp))
  have h₂ : ∀ᶠ w in 𝓝 z, ‖z⁻¹‖ / 2 < ‖w⁻¹‖ :=
    (continuousAt_id.inv₀ hz).norm.tendsto.eventually (lt_mem_nhds (half_lt_self hq))
  filter_upwards [h₁, h₂] with w hw hw'
  intro hr p
  have hr' : 0 ≤ w⁻¹.re := by rw [inv_re]; exact div_nonneg hr (normSq_nonneg _)
  rw [rotated, norm_mul, weight, mul_pow, mul_mul_mul_comm A B]
  exact mul_le_mul (hA w hr hw.le p.1) (hB w⁻¹ hr' hw'.le p.2) (norm_nonneg _)
    ((norm_nonneg _).trans (hA w hr hw.le p.1))

def rotation (μ : Measure Cone) (f g : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ p, rotated f g z p ∂μ

theorem rotation_analytic (hμ : Integrable weight μ) (hf : NullTest f) (hg : NullTest g)
    (z : ℂ) (hz : 0 < z.re) : AnalyticAt ℂ (rotation μ f g) z := by
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  obtain ⟨C, hC⟩ := rotated_bound hf hg hn
  refine analytic_integral (F := rotated f g)
    (fun w => (rotated_continuous hf hg w).aestronglyMeasurable) (hμ.const_mul C) ?_
  filter_upwards [hC, (continuous_re.tendsto z).eventually (lt_mem_nhds hz)] with w hw hw'
  have hn' : w ≠ 0 := by rintro rfl; simp at hw'
  exact fun p => ⟨(rotated_analytic hf hg hn' p).differentiableAt, hw (le_of_lt hw') p⟩

theorem rotation_continuousWithinAt (hμ : Integrable weight μ)
    (hf : NullTest f) (hg : NullTest g) {z : ℂ} (hz : z ≠ 0) :
    ContinuousWithinAt (rotation μ f g) {w : ℂ | 0 < w.re} z := by
  obtain ⟨C, hC⟩ := rotated_bound hf hg hz
  refine continuousWithinAt_of_dominated (F := rotated f g)
    (.of_forall fun w => (rotated_continuous hf hg w).aestronglyMeasurable) ?_
    (hμ.const_mul C) (ae_of_all _ fun p =>
      (rotated_analytic hf hg hz p).continuousAt.continuousWithinAt)
  filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hr
  exact ae_of_all _ (hw (le_of_lt hr))

theorem BoostInvariant.rotation_eq (hb : BoostInvariant μ) (hμ : Integrable weight μ)
    (hf : NullTest f) (hg : NullTest g) {z : ℂ} (hr : 0 ≤ z.re) (hz : z ≠ 0) :
    rotation μ f g z = rotation μ f g 1 := by
  have h : ∀ w : ℂ, 0 < w.re → rotation μ f g w = rotation μ f g 1 := by
    apply analytic_eq_right (G := fun _ => rotation μ f g 1)
      (rotation_analytic hμ hf hg) (fun _ _ => analyticAt_const)
    intro c hc
    have h := integral_map (μ := μ) (boost_measurable c).aemeasurable
      (rotated_continuous hf hg 1).aestronglyMeasurable
    rw [hb c hc] at h
    rw [rotation, rotation, h]
    apply integral_congr_ae
    refine ae_of_all _ fun p => ?_
    simp only [rotated, inv_one, one_mul, boost_fst hc, boost_snd hc, ofReal_mul,
      ofReal_inv, div_eq_mul_inv, mul_comm (↑c : ℂ)⁻¹]
  let Z := fun t : ℝ => (t : ℂ) + z
  have hZ : Tendsto Z (𝓝[>] 0) (𝓝[{w : ℂ | 0 < w.re}] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hC : Continuous Z := by unfold Z; fun_prop
      have ht := (hC.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [show Z 0 = z by simp [Z]] at ht
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact add_pos_of_pos_of_nonneg (ofReal_re t ▸ (show 0 < t from ht)) hr
  have hlim := (rotation_continuousWithinAt hμ hf hg hz).tendsto.comp hZ
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [tendsto_nhdsWithin_iff.mp hZ |>.2] with t ht
  exact (h _ ht).symm

theorem packetLaplace_real (f : ℝ → ℝ) (a : ℝ) :
    conj (packetLaplace f a) = packetLaplace f a := by
  simp only [packetLaplace, ← integral_conj, map_mul, ← exp_conj, map_neg, conj_ofReal]

theorem rotated_boundary (f g : ℝ → ℝ) (p : Cone) :
    rotated f g (-I) p = pairPacket f g p := by
  simp only [rotated, pairPacket, packetLaplace, packet, wave, inv_neg, inv_I, neg_neg,
    ofReal_mul, ofReal_neg]
  congr 1 <;> apply integral_congr_ae <;> refine ae_of_all _ fun t => ?_
  · ring_nf
  · ring_nf

theorem BoostInvariant.spacelike (hb : BoostInvariant μ) (hμ : Integrable weight μ) :
    Spacelike μ := by
  intro f g hf hg
  have h : (∫ p, pairPacket f g p ∂μ) = rotation μ f g 1 := by
    rw [← hb.rotation_eq hμ hf hg (z := -I) (by simp) (neg_ne_zero.mpr I_ne_zero)]
    simp only [rotation, rotated_boundary]
  rw [h, rotation, ← integral_conj]
  simp only [rotated, inv_one, one_mul, map_mul, packetLaplace_real]

theorem spacelike_iff_boostInvariant (hμ : Integrable weight μ) :
    Spacelike μ ↔ BoostInvariant μ :=
  ⟨fun h => h.boostInvariant hμ, fun h => h.spacelike hμ⟩

theorem spacelike_iff_front (hμ : Integrable weight μ) : Spacelike μ ↔ Front μ :=
  (spacelike_iff_boostInvariant hμ).trans (front_iff_boostInvariant hμ).symm

end Quench
end
