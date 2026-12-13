module

public import Quench.Response.Laboratory

/-!
# Identifying the limit of a sequence of spectra

The measures before taking the limit can be different at every scale. We assume
tightness only after multiplication by a positive weight. The threshold, front
and measurements are all tested on the original spectra. Any limit of the finite
weighted measures has a unique underlying spectrum, so the entire family converges.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex
open scoped NNReal ENNReal

namespace Quench

variable {ι : Type*} {l l' : Filter ι} {ν : ι → Measure Lab} {w : Lab → ℝ}
    {γ x A a d : ℝ} {σ : Measure Lab} {μ : Measure Cone}

structure WeightedLimit (ν : ι → Measure Lab) (l : Filter ι) (w : Lab → ℝ)
    (σ : Measure Lab) : Prop where
  finite : ∀ i, Integrable w (ν i)
  limiting : Integrable w σ
  tends : Tendsto (fun i => tilt w (ν i) (finite i)) l (𝓝 (tilt w σ limiting))

theorem WeightedLimit.integrals (h : WeightedLimit ν l w σ) (hw : PositiveWeight w)
    {𝕜 : Type*} [RCLike 𝕜] {f : Lab → 𝕜} (hc : Controlled w f) :
    Tendsto (fun i => ∫ p, f p ∂(ν i)) l (𝓝 (∫ p, f p ∂σ)) := by
  simpa only [hw.untilt_tilt] using hc.tendsto_of_tilt hw h.finite h.tends

theorem controlled_of_compact {Ω : Type*} [TopologicalSpace Ω] {w : Ω → ℝ}
    (hw : PositiveWeight w) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Ω → E} (hc : Continuous f) (hs : HasCompactSupport f) :
    Controlled w f := by
  let g := fun p => (w p)⁻¹ • f p
  have hg : Continuous g := (hw.continuous.inv₀ (fun p => (hw.pos p).ne')).smul hc
  obtain ⟨C, hC⟩ := hs.isCompact.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨hc, max 0 C, fun p => ?_⟩
  by_cases h : f p = 0
  · rw [h, norm_zero]
    exact mul_nonneg (le_max_left _ _) (hw.pos _).le
  have he := hC p (subset_closure h)
  change ‖(w p)⁻¹ • f p‖ ≤ C at he
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hw.pos p).le),
    inv_mul_le_iff₀ (hw.pos p), mul_comm] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw.pos _).le)

theorem WeightedLimit.compact_tests (h : WeightedLimit ν l w σ) (hw : PositiveWeight w)
    {𝕜 : Type*} [RCLike 𝕜] {f : Lab → 𝕜} (hc : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun i => ∫ p, f p ∂(ν i)) l (𝓝 (∫ p, f p ∂σ)) :=
  h.integrals hw (controlled_of_compact hw hc hs)

theorem Threshold.mono (ht : Threshold ν l γ) (hl : l' ≤ l) : Threshold ν l' γ :=
  fun M ε hM hε => (ht M ε hM hε).mono_left hl

theorem LimitingFront.mono (hf : LimitingFront ν l γ) (hl : l' ≤ l) : LimitingFront ν l' γ :=
  fun f g h₁ h₂ => (hf f g h₁ h₂).mono_left hl

theorem identify_limit [l.NeBot] (ht : Threshold ν l γ) (hf : LimitingFront ν l γ)
    (hw : LabWeight w) (hγ : |γ| ≤ 1) (hi : ∀ i, Integrable w (ν i))
    (hk : TightFamily (fun i => tilt w (ν i) (hi i)))
    (hu : ∀ (l' : Filter ι) [l'.NeBot], l' ≤ l → ∀ μ : Measure Cone,
      Integrable weight μ → Spacelike μ → WeightedLimit ν l' w (μ.map (laboratory γ)) →
      μ.map (laboratory γ) = σ) : WeightedLimit ν l w σ := by
  have he (l' : Filter ι) [l'.NeBot] (hl : l' ≤ l) (ρ : FiniteMeasure Lab)
      (hp : Tendsto (fun i => tilt w (ν i) (hi i)) l' (𝓝 ρ)) : untilt w ρ = σ := by
    obtain ⟨μ, hμ, h₁, h₂⟩ := cone_limit (ht.mono hl) (hf.mono hl) hw hγ hi hp
    rw [← hμ]
    apply hu l' hl μ h₁ h₂
    rw [hμ]
    exact ⟨hi, hw.untilt_integrable ρ, by rw [hw.tilt_untilt]; exact hp⟩
  obtain ⟨ρ,hp,hρ⟩ := hk.converges hw.toPositiveWeight he
  rw [← hρ]
  exact ⟨hi, hw.untilt_integrable ρ, by rw [hw.tilt_untilt]; exact hp⟩

def heatProbe (t : ℝ) (q : Lab) := Real.exp (-t * |q.2|)

theorem heatProbe_controlled (hb : timeWeight ≤ w) {t : ℝ} (ht : 0 < t) :
    Controlled w (heatProbe t) := by
  have hu : 0 < 2/t := by positivity
  refine ⟨by unfold heatProbe; fun_prop, (2/t)^2 * (1+(2/t)⁻¹)^2, fun q => ?_⟩
  let u := |q.2|.toNNReal
  have he : (u : ℝ) = |q.2| := Real.coe_toNNReal _ (abs_nonneg _)
  rw [heatProbe, Real.norm_of_nonneg (Real.exp_pos _).le, ← he]
  refine (exp_powerRes ht u).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (powerRes_bound 0 hu le_rfl u).trans ?_
  simpa only [powerRes, he, zero_add, timeWeight, softWeight] using
    mul_le_mul_of_nonneg_left (hb q) (sq_nonneg (1+(2/t)⁻¹))

theorem heatProbe_laboratory (hγ : |γ| ≤ 1) (t : ℝ) (p : Cone) :
    heatProbe t (laboratory γ p) = heat (t*(1+γ)) (t*(1-γ)) p := by
  rw [heatProbe, abs_of_nonneg (laboratory_energy_nonneg hγ p), heat, ← Real.exp_add]
  simp only [laboratory, momentum]
  congr 1
  ring

theorem heatProbe_integral (hγ : |γ| < 1) (μ : Measure Cone) (t : ℝ) :
    (∫ q, heatProbe t q ∂(μ.map (laboratory γ))) =
      autocorrelation μ ((1+γ) / Real.sqrt (1-γ^2)) (t * Real.sqrt (1-γ^2)) := by
  rw [integral_map (laboratory_continuous γ).aemeasurable
    (by unfold heatProbe; fun_prop : AEStronglyMeasurable (heatProbe t) _), ← drift_clock hγ]
  simp only [heatProbe_laboratory hγ.le, laplace]

/-- Imaginary-time data at a countable set of physical times. -/
def TimeSamples (ν : ι → Measure Lab) (l : Filter ι) (a d : ℝ) (H : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, Tendsto (fun i => ∫ q, heatProbe (a+k*d) q ∂(ν i)) l (𝓝 (H (a+k*d)))

theorem TimeSamples.mono {H : ℝ → ℝ} (h : TimeSamples ν l a d H) (hl : l' ≤ l) :
    TimeSamples ν l' a d H := fun k => (h k).mono_left hl

theorem drift_positive (hγ : |γ| < 1) :
    0 < Real.sqrt (1-γ^2) ∧ 0 < (1+γ) / Real.sqrt (1-γ^2) := by
  have h₁ : 0 < 1+γ := by linarith [(abs_lt.mp hγ).1]
  have h₂ : 0 < 1-γ := by linarith [(abs_lt.mp hγ).2]
  have h₃ := Real.sqrt_pos_of_pos (by nlinarith [mul_pos h₁ h₂] : 0 < 1-γ^2)
  exact ⟨h₃, div_pos h₁ h₃⟩

theorem TimeSamples.limit [l.NeBot] {H : ℝ → ℝ} (h : TimeSamples ν l a d H)
    (hw : LabWeight w) (hb : timeWeight ≤ w) (hγ : |γ| < 1) (ha : 0 < a) (hd : 0 < d)
    (hl : WeightedLimit ν l w (μ.map (laboratory γ))) (k : ℕ) :
    autocorrelation μ ((1+γ)/Real.sqrt (1-γ^2))
      (a*Real.sqrt (1-γ^2)+k*(d*Real.sqrt (1-γ^2))) = H (a+k*d) := by
  rw [show a*Real.sqrt (1-γ^2)+k*(d*Real.sqrt (1-γ^2)) = (a+k*d)*Real.sqrt (1-γ^2) by ring,
    ← heatProbe_integral hγ]
  exact tendsto_nhds_unique (hl.integrals hw.toPositiveWeight
    (heatProbe_controlled hb (by positivity))) (h k)


/-- This implication is independent of a power law. A reference spectrum with
coincident speeds is fixed by the measured time trace on one discrete clock. -/
theorem temporal_scaling [l.NeBot] (ht : Threshold ν l γ) (hf : LimitingFront ν l γ)
    (hw : LabWeight w) (hb : timeWeight ≤ w) (hγ : |γ| < 1) (hi : ∀ i, Integrable w (ν i))
    (hk : TightFamily (fun i => tilt w (ν i) (hi i))) (ha : 0 < a) (hd : 0 < d)
    (hμ : Integrable weight μ) (hc : Spacelike μ)
    (hm : TimeSamples ν l a d (fun t => ∫ q, heatProbe t q ∂(μ.map (laboratory γ)))) :
    WeightedLimit ν l w (μ.map (laboratory γ)) := by
  apply identify_limit ht hf hw hγ.le hi hk
  intro l' _ hl μ' hμ' hc' hlim
  have ⟨hr, hu⟩ := drift_positive hγ
  have he : μ' = μ := by
    apply spacelike_universality hμ' hμ hc' hc hu hu (mul_pos ha hr) (mul_pos hd hr)
    intro k
    rw [(hm.mono hl).limit hw hb hγ ha hd hlim, heatProbe_integral hγ,
      show (a+k*d)*Real.sqrt (1-γ^2) = a*Real.sqrt (1-γ^2)+k*(d*Real.sqrt (1-γ^2)) by ring]
  exact congrArg (Measure.map (laboratory γ)) he

def continuum (γ x A : ℝ) : Measure Lab :=
  (ENNReal.ofReal A • powerSpectrum x).map (laboratory γ)

theorem drift_power (hγ : |γ| < 1) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    (t * Real.sqrt (1-γ^2)) ^ (-2*x) = (1-γ^2) ^ (-x) * t ^ (-2*x) := by
  have hr := (drift_positive hγ).1
  have h : (Real.sqrt (1-γ^2)) ^ (-2*x) = (1-γ^2) ^ (-x) := by
    rw [show -2*x = 2*(-x) by ring, Real.rpow_mul hr.le, Real.rpow_two,
      Real.sq_sqrt (Real.sqrt_pos.mp hr).le]
  rw [Real.mul_rpow ht.le hr.le, h, mul_comm]

theorem temporal_power_scaling [l.NeBot] (ht : Threshold ν l γ) (hf : LimitingFront ν l γ)
    (hw : LabWeight w) (hb : timeWeight ≤ w) (hγ : |γ| < 1) (hi : ∀ i, Integrable w (ν i))
    (hk : TightFamily (fun i => tilt w (ν i) (hi i))) (ha : 0 < a) (hd : 0 < d)
    (hx : 0 < x) (hx' : x < 2) (hA : 0 ≤ A)
    (hm : TimeSamples ν l a d (fun t => A * ((1-γ^2) ^ (-x) * t ^ (-2*x)))) :
    WeightedLimit ν l w (continuum γ x A) := by
  have hi' := (powerSpectrum_integrable hx hx').smul_measure (μ := powerSpectrum x)
    (ENNReal.ofReal_ne_top (r := A))
  have hs := (spacelike_iff_front hi').mpr ((powerSpectrum_front hx hx').smul _)
  apply temporal_scaling ht hf hw hb hγ hi hk ha hd hi' hs
  intro k
  have hp : 0 < a + k * d := by positivity
  obtain ⟨hr, hu⟩ := drift_positive hγ
  dsimp only
  rw [heatProbe_integral hγ, autocorrelation_smul _ _ _ _ hA,
    autocorrelation_power hx hu (mul_pos hp hr), drift_power hγ x hp]
  exact hm k

def SpatialTests (ν : ι → Measure Lab) (l : Filter ι) (G : ℝ → ℂ) : Prop :=
  ∀ f, NullTest f → Tendsto (fun i => ∫ q, packet f q.1 ∂(ν i)) l (𝓝 (∫ X, (f X : ℂ) * G X))

theorem SpatialTests.mono {G : ℝ → ℂ} (h : SpatialTests ν l G) (hl : l' ≤ l) :
    SpatialTests ν l' G := fun f hf => (h f hf).mono_left hl

theorem spatial_packet_controlled {f : ℝ → ℝ} (hf : NullTest f) (hb : spaceWeight ≤ w) :
    Controlled w (fun q => packet f q.1) := by
  obtain ⟨C, hC⟩ := hf.packet_decay
  have hp : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  exact ⟨hf.packet_continuous.comp continuous_fst, C, fun p =>
    (hC _).trans (mul_le_mul_of_nonneg_left (hb p) hp)⟩

theorem WeightedLimit.momentum_integrable
    (hl : WeightedLimit ν l w (μ.map (laboratory γ))) (hb : spaceWeight ≤ w) :
    Integrable (softWeight ∘ momentum) μ := by
  have h : Integrable spaceWeight (μ.map (laboratory γ)) := hl.limiting.mono'
    spaceWeight_labWeight.continuous.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (spaceWeight_labWeight.pos _).le]; exact hb p)
  exact h.comp_measurable (laboratory_continuous _).measurable

theorem SpatialTests.limit [l.NeBot] {G : ℝ → ℂ} (h : SpatialTests ν l G)
    (hw : LabWeight w) (hb : spaceWeight ≤ w)
    (hl : WeightedLimit ν l w (μ.map (laboratory γ))) : SpatialData μ G := by
  intro f hf
  have hc := spatial_packet_controlled hf hb
  have he := tendsto_nhds_unique (hl.integrals hw.toPositiveWeight hc) (h f hf)
  rw [integral_map (laboratory_continuous _).aemeasurable hc.continuous.aestronglyMeasurable] at he
  exact he

/-- A spatial limit of the static correlations on the open half-line determines
every part of the momentum and energy spectrum. -/
theorem spatial_scaling [l.NeBot] (ht : Threshold ν l γ) (hf : LimitingFront ν l γ)
    (hw : LabWeight w) (hb : spaceWeight ≤ w) (hγ : |γ| ≤ 1) (hi : ∀ i, Integrable w (ν i))
    (hk : TightFamily (fun i => tilt w (ν i) (hi i)))
    (hμ : Integrable weight μ) (hc : Spacelike μ) (hm : SpatialTests ν l (diagonal μ)) :
    WeightedLimit ν l w (μ.map (laboratory γ)) := by
  apply identify_limit ht hf hw hγ hi hk
  intro l' _ hl μ' hμ' hc' hlim
  have he : μ' = μ := by
    apply spectral_universality hμ' hμ (hc'.front hμ') (hc.front hμ)
    intro r hr
    have h := spatial_law hc' (hlim.momentum_integrable hb) ((hm.mono hl).limit hw hb hlim)
      (diagonal_continuous hμ) hr
    rwa [diagonal, transform_real, ofReal_inj] at h
  exact congrArg (Measure.map (laboratory γ)) he

theorem spatial_power_scaling [l.NeBot] (ht : Threshold ν l γ) (hf : LimitingFront ν l γ)
    (hw : LabWeight w) (hb : spaceWeight ≤ w) (hγ : |γ| ≤ 1) (hi : ∀ i, Integrable w (ν i))
    (hk : TightFamily (fun i => tilt w (ν i) (hi i)))
    (hx : 0 < x) (hx' : x < 2) (hA : 0 ≤ A)
    (hm : SpatialTests ν l (fun r => ↑(A * r ^ (-2*x)))) :
    WeightedLimit ν l w (continuum γ x A) := by
  apply identify_limit ht hf hw hγ hi hk
  intro l' _ hl μ' _ hc' hlim
  rw [spatial_power_spectrum hc' (hlim.momentum_integrable hb) hx hx' hA
    ((hm.mono hl).limit hw hb hlim), continuum]

end Quench
end
