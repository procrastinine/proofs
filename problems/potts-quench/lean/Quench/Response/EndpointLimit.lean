module

public import Quench.Response.Damping

/-!
# From a spectral limit to a signed-time quench curve

A smooth measurement window can be removed from the continuum answer as
soon as it includes the causal cone for the measured times. Local convergence
in L¹ controls both null boundaries. The corresponding weak convergence
on the spectral side is strong enough to keep the time endpoint sharp.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped ContDiff

namespace Quench

variable {x A γ R σ : ℝ} {m : Mode} {χ : ℝ → ℝ}

theorem modeIntegral_dist {g h d : ℝ × ℝ → ℝ} (hg : IntegrableOn g (window R) volume)
    (hh : IntegrableOn h (window R) volume) (ht : |m.time| ≤ R)
    (hd : Measurable d) {C : ℝ} (hb : ∀ p, ‖d p‖ ≤ C) :
    dist (modeIntegral R (fun p => d p * g p) m) (modeIntegral R (fun p => d p * h p) m)
      ≤ C * ∫ p in window R, ‖g p - h p‖ := by
  have hi : IntegrableOn (fun p => d p * g p) (window R) volume :=
    Integrable.bdd_mul hg hd.aestronglyMeasurable (ae_of_all _ hb)
  have hj : IntegrableOn (fun p => d p * h p) (window R) volume :=
    Integrable.bdd_mul hh hd.aestronglyMeasurable (ae_of_all _ hb)
  have he := detected_bound hi hj (pulse_mem R m)
  rw [dist_comm, modeIntegral_eq hi ht, modeIntegral_eq hj ht]
  have he' : (∫ p in window R, ‖d p * g p - d p * h p‖) ≤ C * ∫ p in window R, ‖g p - h p‖ := by
    rw [← integral_const_mul]
    refine integral_mono (Integrable.norm (Integrable.sub hi hj))
      ((Integrable.norm (Integrable.sub hg hh)).const_mul _) (fun p => ?_)
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)
  split_ifs
  · exact he.trans he'
  · rw [dist_neg_neg]
    exact he.trans he'

theorem projected_response_limit (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A)
    (hR : 0 < R) (ht : |m.time| ≤ R) {d : ℝ × ℝ → ℝ} (hd : Measurable d)
    {C : ℝ} (hb : ∀ p, ‖d p‖ ≤ C) :
    Tendsto (fun σ => modeIntegral R (fun p => d p *
      response (ENNReal.ofReal A • powerSpectrum x) σ p.2 p.1) m)
      (𝓝[>] 0) (𝓝 (modeIntegral R (fun p => d p * (A * commutator x p.2 p.1)) m)) := by
  have h := (response_L1 hx hx' hA hR).const_mul C
  rw [mul_zero] at h
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,h.eventually (gt_mem_nhds hε)] with σ hσ h'
  exact (modeIntegral_dist (response_power_integrable hx hx' hA hσ hR)
    (Integrable.const_mul (commutator_integrable hx hx' hR) A) ht hd hb).trans_lt h'

/-- The laboratory window includes the portion of the cone reached between 0 and s. -/
def CoversCone (χ : ℝ → ℝ) (γ s : ℝ) : Prop :=
  ∀ X, |X| ≤ (1+|γ|) * |s| → χ X = 1

theorem projected_curve (ht : |m.time| ≤ R) (hs : CoversCone χ m.drift m.time) (x A : ℝ) :
    modeIntegral R (fun p => χ (p.2 + m.drift*p.1) * (A * commutator x p.2 p.1)) m =
      A * curve x m.drift m.momentum m.time := by
  rw [← modeIntegral_limit x A ht]
  unfold modeIntegral
  apply intervalIntegral.integral_congr
  intro T hT
  apply integral_congr_ae
  refine ae_of_all _ fun X => ?_
  dsimp only
  rcases le_total |T| |X| with h | h
  · simp [commutator_outside x h]
  have hb := time_interval_bound hT
  have hx : |X + m.drift*T| ≤ (1+|m.drift|) * |m.time| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, add_mul, one_mul]
    exact add_le_add (h.trans hb) (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
  rw [hs _ hx, one_mul]

/-- Any integrable window that covers the causal cone gives the same answer. -/
theorem endpoint_continuum (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A)
    (hc : Continuous χ) (hk : HasCompactSupport χ) {κ s : ℝ} (hs : CoversCone χ γ s)
    (hi : Integrable (endpointProbe χ (κ,s)) (continuum γ x A)) :
    endpoint (continuum γ x A) χ (κ,s) = A * curve x γ κ s := by
  let μ := ENNReal.ofReal A • powerSpectrum x
  have hμ : Integrable weight μ :=
    (powerSpectrum_integrable hx (by linarith)).smul_measure ENNReal.ofReal_ne_top
  have hp : Continuous (endpointProbe χ (κ,s)) :=
    (endpointProbe_continuous hc hk).comp (continuous_const.prodMk continuous_id)
  obtain ⟨M,hM⟩ := hk.isCompact.exists_bound_of_continuousOn
    (continuous_id.continuousOn (s := tsupport χ))
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc
  let R := max (M + |γ| * |s|) |s| + 1
  have ht : |s| ≤ R := le_trans (le_max_right _ _) (le_add_of_nonneg_right zero_le_one)
  have hR : 0 < R := add_pos_of_nonneg_of_pos ((abs_nonneg s).trans (le_max_right _ _)) one_pos
  let d := fun p : ℝ × ℝ => χ (p.2 + γ*p.1)
  let m : Mode := ⟨γ,κ,s⟩
  have hd : Measurable d := by unfold d; fun_prop
  have hy := projected_response_limit (m := m) hx hx' hA hR ht hd
    (C := C) (fun _ => hC _)
  rw [projected_curve (χ := χ) (m := m) ht hs] at hy
  refine tendsto_nhds_unique (damped_limit (μ := μ) (γ := γ) hp hi) (hy.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (damped_endpoint hμ hσ hc hk γ κ s (M := M) (R := R)
    (fun X hX => hM X hX) (lt_of_le_of_lt (le_max_left _ _) (lt_add_one _))).symm

theorem WeightedLimit.quench {ι : Type*} {l : Filter ι} {ν : ι → Measure Lab} {w : Lab → ℝ}
    (h : WeightedLimit ν l w (continuum γ x A)) (hw : PositiveWeight w) (he : windowWeight ≤ w)
    (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A) (hs : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    {H : Set (ℝ × ℝ)} (hH : IsCompact H) (hχ : ∀ y ∈ H, CoversCone χ γ y.2) :
    TendstoUniformlyOn (fun i => Quench.endpoint (ν i) χ)
      (fun y => A * curve x γ y.1 y.2) l H := by
  refine (h.endpoint hw he hs hk hH).congr_right (fun y hy => ?_)
  exact endpoint_continuum hx hx' hA hs.continuous hk (hχ y hy)
    ((endpointProbe_controlled hs hk he y).integrable h.limiting)

end Quench
end
