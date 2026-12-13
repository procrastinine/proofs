module

public import Quench.Response.Resolvent
public import Mathlib.Analysis.Convex.PathConnected

/-!
# The front and the spectrum

For measures on the energy cone with integrable product weight, absence of a spacelike
signal is equivalent to invariance of the entire spectral measure under boosts.
The converse uses the identity theorem up to nonzero imaginary arguments.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex
open scoped NNReal

namespace Quench

/-- The two null energies scale inversely. Only positive parameters are used below. -/
def boost (c : ℝ) (p : Cone) : Cone := (c.toNNReal * p.1, p.2 / c.toNNReal)

def BoostInvariant (μ : Measure Cone) : Prop := ∀ c : ℝ, 0 < c → μ.map (boost c) = μ

theorem boost_measurable (c : ℝ) : Measurable (boost c) := by
  unfold boost
  fun_prop

theorem boost_fst {c : ℝ} (hc : 0 < c) (p : Cone) :
    ((boost c p).1 : ℝ) = c * (p.1 : ℝ) := by
  simp only [boost, NNReal.coe_mul, Real.coe_toNNReal _ hc.le]

theorem boost_snd {c : ℝ} (hc : 0 < c) (p : Cone) :
    ((boost c p).2 : ℝ) = (p.2 : ℝ) / c := by
  simp only [boost, NNReal.coe_div, Real.coe_toNNReal _ hc.le]

theorem probe_boost {c : ℝ} (hc : 0 < c) (z w : ℂ) (p : Cone) :
    probe z w (boost c p) = probe (z / c) (w * c) p := by
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  simp only [probe, res, boost_fst hc, boost_snd hc, ofReal_mul, ofReal_div, ← mul_inv]
  congr 2
  field_simp

theorem weight_boost {c : ℝ} (hc : 0 < c) (p : Cone) :
    weight (boost c p) = powerRes 0 (1 / c) p.1 * powerRes 0 c p.2 := by
  simp only [weight, powerRes, boost_fst hc, boost_snd hc, zero_add, ← mul_pow, ← mul_inv]
  congr 2
  field_simp

variable {μ : Measure Cone}

theorem integrable_weight_boost (hμ : Integrable weight μ) {c : ℝ} (hc : 0 < c) :
    Integrable weight (μ.map (boost c)) := by
  rw [integrable_map_measure weight_measurable.aestronglyMeasurable
    (boost_measurable c).aemeasurable]
  simpa only [Function.comp_def, weight_boost hc] using
    product_integrable hμ 0 0 (one_div_pos.mpr hc) hc

theorem reading_boost (μ : Measure Cone) {c : ℝ} (hc : 0 < c) (z w : ℂ) :
    reading (μ.map (boost c)) z w = reading μ (z / c) (w * c) := by
  rw [reading, integral_map (boost_measurable c).aemeasurable
    (probe_measurable _ _).aestronglyMeasurable]
  simp only [probe_boost hc, reading]

/-- No Lorentz covariance of the spectrum is assumed. The spacelike tests imply it. -/
theorem Front.boostInvariant (hf : Front μ) (hμ : Integrable weight μ) : BoostInvariant μ := by
  intro c hc
  apply reading_ext (integrable_weight_boost hμ hc) hμ
  intro s t hs ht
  rw [reading_boost μ hc]
  have hd : 0 < s * t := mul_pos hs ht
  have hz : 0 < s / c := div_pos hs hc
  have h := boost_reading hμ hf hd (z := ((s/c : ℝ) : ℂ)) (w := s)
    (by simpa using hz.le) (by simpa using hs.le)
    (ofReal_ne_zero.mpr hz.ne') (ofReal_ne_zero.mpr hs.ne')
  have h1 : ((s * t : ℝ) : ℂ) / ((s/c : ℝ) : ℂ) = (t : ℂ) * c := by
    rw [← ofReal_div, ← ofReal_mul, ofReal_inj]
    field_simp
  have h2 : ((s * t : ℝ) : ℂ) / s = t := by
    rw [← ofReal_div, ofReal_inj]
    field_simp
  rwa [h1, h2, ofReal_div] at h

/-- Analytic functions that agree on the positive real ray agree on any connected
region of analyticity through one. -/
theorem analytic_eq_of_real_ray {F G : ℂ → ℂ} {S : Set ℂ}
    (hF : AnalyticOnNhd ℂ F S) (hG : AnalyticOnNhd ℂ G S) (hs : IsPreconnected S)
    (h1 : (1 : ℂ) ∈ S) (hr : ∀ s : ℝ, 0 < s → F s = G s) : EqOn F G S := by
  have hseq : Tendsto Complex.ofReal (𝓝[≠] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_ofReal.tendsto 1).mono_left
        (nhdsWithin_le_nhds (s := ({1} : Set ℝ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with s hs'
      simpa using (show s ≠ 1 from hs')
  apply hF.eqOn_of_preconnected_of_frequently_eq hG hs h1
  apply hseq.frequently
  exact ((lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds).frequently.mono hr

theorem analytic_eq_right {F G : ℂ → ℂ}
    (hF : ∀ z : ℂ, 0 < z.re → AnalyticAt ℂ F z)
    (hG : ∀ z : ℂ, 0 < z.re → AnalyticAt ℂ G z)
    (hr : ∀ s : ℝ, 0 < s → F s = G s) : ∀ z : ℂ, 0 < z.re → F z = G z := by
  have hS : Convex ℝ {w : ℂ | 0 < w.re} := convex_halfSpace_gt reLm.isLinear 0
  exact fun z hz => analytic_eq_of_real_ray (fun w hw => hF w hw)
    (fun w hw => hG w hw) hS.isPreconnected (by simp) hr (show z ∈ _ from hz)

/-- Constant values on a positive real interval determine a function analytic near
the closed right half-plane away from zero, including its imaginary boundary. -/
theorem ray_constant {F : ℂ → ℂ}
    (hd : ∀ z : ℂ, 0 ≤ z.re → z ≠ 0 → AnalyticAt ℂ F z)
    (hr : ∀ s : ℝ, 0 < s → F s = F 1) :
    ∀ z : ℂ, 0 ≤ z.re → z ≠ 0 → F z = F 1 := by
  let S := {w : ℂ | 0 ≤ w.re ∧ w ≠ 0}
  have h1 : (1 : ℂ) ∈ S := ⟨by simp, one_ne_zero⟩
  have hs : StarConvex ℝ 1 S := by
    intro w hw a b h₁ h₂ hab
    by_cases ha : a = 0
    · have hb : b = 1 := by simpa only [ha, zero_add] using hab
      simpa [ha, hb] using hw
    have hp : 0 < (a • (1 : ℂ) + b • w).re := by
      simp only [add_re, smul_re, one_re, smul_eq_mul, mul_one]
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne h₁ (Ne.symm ha)) (mul_nonneg h₂ hw.1)
    exact ⟨hp.le, fun he => by rw [he, zero_re] at hp; exact lt_irrefl _ hp⟩
  have hana : AnalyticOnNhd ℂ F S := fun z hz => hd z hz.1 hz.2
  exact fun z hz hn => analytic_eq_of_real_ray (G := fun _ => F 1) hana analyticOnNhd_const
    (hs.isPathConnected h1).isConnected.isPreconnected h1 hr (show z ∈ S from ⟨hz, hn⟩)

theorem BoostInvariant.front (hb : BoostInvariant μ) (hμ : Integrable weight μ) : Front μ := by
  intro d hd z hr hz
  let F := fun w : ℂ => reading μ w (d / w)
  have h : ∀ w : ℂ, 0 ≤ w.re → w ≠ 0 → F w = F 1 := by
    apply ray_constant (fun _ hr' hw => analytic_reading hμ hd hr' hw)
    intro s hs
    have hp : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
    have eq := reading_boost μ hs s (d / (s : ℂ))
    rw [hb s hs, div_self hp, div_mul_cancel₀ _ hp] at eq
    simpa only [F, div_one] using eq
  exact (h z hr.ge hz).trans (h (-z) (by simp [hr]) (neg_ne_zero.mpr hz)).symm

/-- **Cone criterion.** The spacelike filter test is necessary and sufficient for
boost invariance in the indicated integrability class. -/
theorem front_iff_boostInvariant (hμ : Integrable weight μ) : Front μ ↔ BoostInvariant μ :=
  ⟨fun hf => hf.boostInvariant hμ, fun hb => hb.front hμ⟩

end Quench
end
