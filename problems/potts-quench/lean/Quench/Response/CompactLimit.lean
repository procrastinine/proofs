module

public import Quench.Response.LatticeCriterion
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Identifying a limit on compact tests

For locally finite measures we can identify subsequential weighted
limits using just continuous compactly supported tests. Conversely,
convergence on compact tests and saturation of a positive integral
control all smaller nonnegative continuous probes.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Quench

def CompactLimit {ι Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    (ν : ι → Measure Ω) (l : Filter ι) (σ : Measure Ω) : Prop :=
  ∀ f : Ω → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun i => ∫ q, f q ∂ν i) l (𝓝 (∫ q, f q ∂σ))

variable {ι : Type*} {l l' : Filter ι} {ν : ι → Measure Lab} {σ ρ : Measure Lab} {w : Lab → ℝ}

theorem PositiveWeight.finiteOnCompacts {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    {σ : Measure Ω} {w : Ω → ℝ} (hw : PositiveWeight w) (hi : Integrable w σ) :
    IsFiniteMeasureOnCompacts σ := by
  constructor
  intro K hK
  rcases K.eq_empty_or_nonempty with rfl | hk
  · simp
  obtain ⟨q,_,hq⟩ := hK.exists_isMinOn hk hw.continuous.continuousOn
  exact lt_of_le_of_lt (measure_mono (show K ⊆ {p | w q ≤ w p} from fun _ hp => hq hp))
    (hi.measure_ge_lt_top (hw.pos _))

theorem continuum_finiteOnCompacts {x : ℝ} (hx : 0 < x) (hx' : x < 2) (γ A : ℝ) :
    IsFiniteMeasureOnCompacts (continuum γ x A) := by
  have hw : Continuous weight := by
    unfold weight
    fun_prop (disch := intro p; positivity)
  have h : PositiveWeight (weight ∘ projectCone γ) :=
    ⟨hw.comp (projectCone_continuous _), fun _ => weight_pos _⟩
  apply h.finiteOnCompacts
  rw [continuum,integrable_map_measure h.continuous.aestronglyMeasurable
    (laboratory_continuous _).aemeasurable]
  simpa only [Function.comp_def,projectCone_lab] using
    (powerSpectrum_integrable hx hx').smul_measure (c := ENNReal.ofReal A) ENNReal.ofReal_ne_top

theorem WeightedLimit.compactLimit (h : WeightedLimit ν l w σ) (hw : PositiveWeight w) :
    CompactLimit ν l σ := fun _ hc hk => h.compact_tests hw hc hk

theorem CompactLimit.mono (h : CompactLimit ν l σ) (hl : l' ≤ l) : CompactLimit ν l' σ :=
  fun _ hc hk => (h _ hc hk).mono_left hl

theorem CompactLimit.unique [l.NeBot] [IsFiniteMeasureOnCompacts σ] [IsFiniteMeasureOnCompacts ρ]
    (h : CompactLimit ν l σ) (h' : CompactLimit ν l ρ) : σ = ρ := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact tendsto_nhds_unique (h f f.continuous f.hasCompactSupport)
    (h' f f.continuous f.hasCompactSupport)

/-- Tightness for a chosen weight lifts compact-test convergence to that weight. -/
theorem CompactLimit.weightedLimit [l.NeBot] [IsFiniteMeasureOnCompacts σ]
    (h : CompactLimit ν l σ) (hw : PositiveWeight w) (hi : ∀ i, Integrable w (ν i))
    (hk : TightFamily (fun i => tilt w (ν i) (hi i))) : WeightedLimit ν l w σ := by
  have he (l' : Filter ι) [l'.NeBot] (hl : l' ≤ l) (τ : FiniteMeasure Lab)
      (ht : Tendsto (fun i => tilt w (ν i) (hi i)) l' (𝓝 τ)) : untilt w τ = σ := by
    have hτ : WeightedLimit ν l' w (untilt w τ) :=
      ⟨hi,hw.untilt_integrable τ,by rw [hw.tilt_untilt];exact ht⟩
    have := hw.finiteOnCompacts hτ.limiting
    exact (hτ.compactLimit hw).unique (h.mono hl)
  obtain ⟨τ,ht,hτ⟩ := hk.converges hw he
  rw [← hτ]
  exact ⟨hi,hw.untilt_integrable τ,by rw [hw.tilt_untilt];exact ht⟩

def compactCut (n : ℕ) (q : Lab) := max 0 (min 1 ((n:ℝ)+1 - ‖q‖))

theorem compactCut_continuous (n : ℕ) : Continuous (compactCut n) := by unfold compactCut;fun_prop

theorem compactCut_bounds (n : ℕ) (q : Lab) : 0 ≤ compactCut n q ∧ compactCut n q ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem compactCut_compact (n : ℕ) : HasCompactSupport (compactCut n) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Lab) ((n:ℝ)+1)) (fun q hq => ?_)
  rw [Metric.mem_closedBall,dist_zero_right,not_le] at hq
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hq.le))

theorem compactCut_limit {f : Lab → ℝ} (hi : Integrable f σ) :
    Tendsto (fun n => ∫ q, compactCut n q * f q ∂σ) atTop (𝓝 (∫ q, f q ∂σ)) := by
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun n =>
    (compactCut_continuous n).aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (.of_forall fun n => ae_of_all _ fun q => ?_) hi.norm (ae_of_all _ fun q => ?_)
  · rw [norm_mul,Real.norm_of_nonneg (compactCut_bounds n q).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (compactCut_bounds n q).2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖q‖)] with n hn
    rw [compactCut,min_eq_left (by linarith),max_eq_right zero_le_one,one_mul]

theorem CompactLimit.lower (h : CompactLimit ν l σ) {f : Lab → ℝ} (hc : Continuous f)
    (hn : ∀ q, 0 ≤ f q) (hi : ∀ i, Integrable f (ν i)) (hs : Integrable f σ)
    {r : ℝ} (hr : r < ∫ q, f q ∂σ) :
    ∀ᶠ i in l, r < ∫ q, f q ∂ν i := by
  obtain ⟨n,hx⟩ := ((compactCut_limit hs).eventually (lt_mem_nhds hr)).exists
  have ht := h (fun q => compactCut n q * f q) ((compactCut_continuous n).mul hc)
    (compactCut_compact n).mul_right
  filter_upwards [ht.eventually (lt_mem_nhds hx)] with i he
  refine lt_of_lt_of_le he (integral_mono ?_ (hi i) ?_)
  · exact (hi i).bdd_mul (c := 1) (compactCut_continuous n).aestronglyMeasurable
      (ae_of_all _ fun q => by
        rw [Real.norm_of_nonneg (compactCut_bounds n q).1]
        exact (compactCut_bounds n q).2)
  · exact fun q => mul_le_of_le_one_left (hn q) (compactCut_bounds n q).2

theorem CompactLimit.saturated (h : CompactLimit ν l σ) {f g : Lab → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hn : ∀ q, 0 ≤ g q) (hgf : ∀ q, g q ≤ f q)
    (hi : ∀ i, Integrable f (ν i)) (hs : Integrable f σ)
    (ht : Tendsto (fun i => ∫ q, f q ∂ν i) l (𝓝 (∫ q, f q ∂σ))) :
    Tendsto (fun i => ∫ q, g q ∂ν i) l (𝓝 (∫ q, g q ∂σ)) := by
  have hi' {ρ : Measure Lab} (hx : Integrable f ρ) : Integrable g ρ :=
    hx.mono' hg.aestronglyMeasurable (ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (hn q)]; exact hgf _)
  rw [tendsto_order]
  refine ⟨fun _ hr => h.lower hg hn (fun i => hi' (hi i)) (hi' hs) hr, ?_⟩
  intro t ht'
  let u := (t + ∫ q, g q ∂σ)/2
  have hl : (∫ q, f q ∂σ) - u < ∫ q, (f-g) q ∂σ := by
    simp only [Pi.sub_apply,integral_sub hs (hi' hs)]
    unfold u
    linarith
  have hu : (∫ q, f q ∂σ) < (∫ q, f q ∂σ) + (t-u) := by unfold u;linarith
  filter_upwards [ht.eventually (gt_mem_nhds hu),
    h.lower (hf.sub hg) (fun q => sub_nonneg.mpr (hgf q))
      (fun i => (hi i).sub (hi' (hi i))) (hs.sub (hi' hs)) hl] with i h₁ h₂
  simp only [Pi.sub_apply,integral_sub (hi i) (hi' (hi i))] at h₁ h₂
  linarith

end Quench
end
