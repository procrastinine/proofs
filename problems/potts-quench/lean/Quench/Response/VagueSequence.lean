module

public import Quench.Response.CompactLimit
public import Quench.Response.TightSequences

/-!
# Compact tests and positive integral bounds

The limit on continuous compact tests inherits every eventual bound on
a positive continuous weight, even if that weight is only integrable
from some index on. Different weights may have different starting indices.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal

namespace Quench

variable {Ω : Type*} [MetricSpace Ω] [ProperSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {ν : ℕ → Measure Ω} {μ : Measure Ω} {w : Ω → ℝ} {B : ℝ}

theorem PositiveWeight.extract (hw : PositiveWeight w) (x₀ : Ω)
    (hi : ∀ i, Integrable w (ν i)) (hB : 0 < B) (hb : ∀ i, (∫ x, w x ∂ν i) ≤ B) :
    ∃ μ : Measure Ω, IsFiniteMeasureOnCompacts μ ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ CompactLimit (ν ∘ φ) atTop μ := by
  have : Nonempty Ω := ⟨x₀⟩
  obtain ⟨ρ,φ,hφ,ht⟩ := (attenuate_tight x₀ hw hi hB hb).subsequence
  have ha := hw.attenuate x₀
  refine ⟨untilt _ ρ,ha.finiteOnCompacts (ha.untilt_integrable ρ),φ,hφ,fun f hc hk => ?_⟩
  exact (controlled_of_compact ha hc hk).tendsto_of_tilt ha
    (fun i => attenuate_integrable hw x₀ (hi (φ i))) ht

omit [BorelSpace Ω] [ProperSpace Ω] in
theorem CompactLimit.subsequence (h : CompactLimit ν atTop μ)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : CompactLimit (ν ∘ φ) atTop μ :=
  fun _ hc hk => (h _ hc hk).comp hφ

omit [ProperSpace Ω] in
theorem CompactLimit.complex [∀ i, IsFiniteMeasureOnCompacts (ν i)]
    [IsFiniteMeasureOnCompacts μ] (h : CompactLimit ν atTop μ)
    {f : Ω → ℂ} (hc : Continuous f) (hk : HasCompactSupport f) :
    Tendsto (fun i => ∫ q, f q ∂ν i) atTop (𝓝 (∫ q, f q ∂μ)) := by
  have hr := h (Complex.re ∘ f) (Complex.continuous_re.comp hc)
    (hk.comp_left Complex.zero_re)
  have ha := h (Complex.im ∘ f) (Complex.continuous_im.comp hc)
    (hk.comp_left Complex.zero_im)
  have he (σ : Measure Ω) [IsFiniteMeasureOnCompacts σ] :
      (↑(∫ q, (f q).re ∂σ):ℂ) + ↑(∫ q, (f q).im ∂σ)*Complex.I =
        ∫ q, f q ∂σ := by
    have hi := hc.integrable_of_hasCompactSupport (μ := σ) hk
    change (↑(∫ q, RCLike.re (f q) ∂σ):ℂ) + ↑(∫ q, RCLike.im (f q) ∂σ)*Complex.I = _
    rw [integral_re hi,integral_im hi]
    exact Complex.re_add_im _
  simpa only [Function.comp_def,he] using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp ha).mul_const Complex.I)

def ballCut (x₀ : Ω) (r : ℝ) (x : Ω) := max 0 (min 1 (r+1-dist x x₀))

omit [MeasurableSpace Ω] [BorelSpace Ω] [ProperSpace Ω] in
theorem ballCut_continuous (x₀ : Ω) (r : ℝ) : Continuous (ballCut x₀ r) := by
  unfold ballCut
  fun_prop

omit [MeasurableSpace Ω] [BorelSpace Ω] [ProperSpace Ω] in
theorem ballCut_bounds (x₀ : Ω) (r : ℝ) (x : Ω) :
    0 ≤ ballCut x₀ r x ∧ ballCut x₀ r x ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

omit [MeasurableSpace Ω] [BorelSpace Ω] [ProperSpace Ω] in
theorem ballCut_one {x₀ x : Ω} {r : ℝ} (hx : x ∈ Metric.closedBall x₀ r) :
    ballCut x₀ r x = 1 := by
  rw [Metric.mem_closedBall] at hx
  rw [ballCut,min_eq_left (by linarith),max_eq_right zero_le_one]

omit [MeasurableSpace Ω] [BorelSpace Ω] in
theorem ballCut_compact (x₀ : Ω) (r : ℝ) : HasCompactSupport (ballCut x₀ r) := by
  refine HasCompactSupport.intro (isCompact_closedBall x₀ (r+1)) (fun x hx => ?_)
  rw [Metric.mem_closedBall,not_le] at hx
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hx.le))

theorem CompactLimit.bound [IsFiniteMeasureOnCompacts μ]
    (h : CompactLimit ν atTop μ) (x₀ : Ω) (hc : Continuous w) (hp : ∀ p, 0 ≤ w p)
    (hb : ∀ᶠ i in atTop, Integrable w (ν i) ∧ (∫ p, w p ∂ν i) ≤ B) :
    Integrable w μ ∧ (∫ p, w p ∂μ) ≤ B := by
  have hK (n : ℕ) := isCompact_closedBall x₀ (n:ℝ)
  have hw (n : ℕ) := ContinuousOn.integrableOn_compact (μ := μ) (hK n) hc.continuousOn
  have hh (n : ℕ) : (∫ p in Metric.closedBall x₀ (n:ℝ), w p ∂μ) ≤ B := by
    let f := ballCut x₀ n * w
    have h₁ : Continuous f := (ballCut_continuous _ _).mul hc
    have h₂ : HasCompactSupport f := (ballCut_compact _ _).mul_right
    have hi := h₁.integrable_of_hasCompactSupport (μ := μ) h₂
    refine le_trans (setIntegral_mono_on (hw n) hi.integrableOn
      (hK n).measurableSet (fun p hp => by simp [f,ballCut_one hp])) ?_
    refine (setIntegral_le_integral hi (ae_of_all _ fun p =>
      mul_nonneg (ballCut_bounds _ _ _).1 (hp p))).trans (le_of_tendsto (h _ h₁ h₂) ?_)
    filter_upwards [hb] with i hi
    have hn : ∀ p, ‖f p‖ ≤ w p := by
      intro p
      rw [show f p = ballCut x₀ n p * w p from rfl,Real.norm_of_nonneg (mul_nonneg (ballCut_bounds _ _ _).1 (hp p))]
      exact mul_le_of_le_one_left (hp p) (ballCut_bounds _ _ _).2
    exact (integral_mono (hi.1.mono' h₁.aestronglyMeasurable (ae_of_all _ hn)) hi.1
      (fun p => (le_abs_self _).trans (hn p))).trans hi.2
  have ha := aecover_closedBall (μ := μ) (x := x₀)
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hi := ha.integrable_of_integral_bounded_of_nonneg_ae B hw (ae_of_all _ hp)
    (.of_forall hh)
  exact ⟨hi,le_of_tendsto (ha.integral_tendsto_of_countably_generated hi) (.of_forall hh)⟩

/-- The index after which the estimate holds may depend on the weight. -/
theorem CompactLimit.attenuated [IsFiniteMeasureOnCompacts μ]
    (h : CompactLimit ν atTop μ) (x₀ : Ω) (hw : PositiveWeight w)
    (hb : ∀ᶠ i in atTop, Integrable w (ν i) ∧ (∫ p, w p ∂ν i) ≤ B)
    {𝕜 : Type*} [RCLike 𝕜] {f : Ω → 𝕜} (hf : Controlled (attenuate x₀ w) f) :
    Tendsto (fun i => ∫ p, f p ∂ν i) atTop (𝓝 (∫ p, f p ∂μ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  let τ := fun i => ν (i+N)
  have hi : ∀ i, Integrable w (τ i) := fun i => (hN _ (Nat.le_add_left _ _)).1
  have hm : ∀ i, (∫ p, w p ∂τ i) ≤ max B 1 := fun i =>
    (hN _ (Nat.le_add_left _ _)).2.trans (le_max_left _ _)
  have ha := hw.attenuate x₀
  have ht := attenuate_tight x₀ hw hi (lt_of_lt_of_le one_pos (le_max_right _ _)) hm
  have hu (l : Filter ℕ) [l.NeBot] (hl : l ≤ atTop) (ρ : FiniteMeasure Ω)
      (hr : Tendsto (fun i => tilt _ _ (attenuate_integrable hw x₀ (hi i))) l (𝓝 ρ)) :
      untilt (attenuate x₀ w) ρ = μ := by
    have := ha.finiteOnCompacts (ha.untilt_integrable ρ)
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro g
    have hg := controlled_of_compact ha g.continuous g.hasCompactSupport
    exact tendsto_nhds_unique (hg.tendsto_of_tilt ha
      (fun i => attenuate_integrable hw x₀ (hi i)) hr)
      (((h g g.continuous g.hasCompactSupport).comp (tendsto_add_atTop_nat N)).mono_left hl)
  obtain ⟨ρ,hr,he⟩ := ht.converges ha hu
  rw [← he,← tendsto_add_atTop_iff_nat N]
  exact hf.tendsto_of_tilt ha (fun i => attenuate_integrable hw x₀ (hi i)) hr

end Quench
end
