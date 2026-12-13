module

public import Quench.Response.FrontConverse

/-!
# Spectral convergence is equivalent to the two support tests

Under either normalization the support tests are necessary as well as
sufficient for joint convergence on compact tests. The temporal converse
uses one positive heat measurement to exclude an escape of spectral mass
to large momentum at bounded energy.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace Quench

theorem product_le_window (q : Lab) : spaceWeight q * timeWeight q ≤ windowWeight q := by
  rw [windowWeight,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_of_le_one (by positivity : 0 ≤ (1+|q.2|)⁻¹) (inv_le_one_of_one_le₀ (by simp))
      (by decide : 2 ≠ 0)) (spaceWeight_labWeight.pos _).le

theorem spacetimePacket_controlled {w : Lab → ℝ} (he : windowWeight ≤ w)
    {F : (ℝ × ℝ) → ℝ} (hs : ContDiff ℝ ∞ F) (hk : HasCompactSupport F) :
    Controlled w (spacetimePacket F) := by
  obtain ⟨hc,C,hC⟩ := spacetimePacket_product hs hk
  refine ⟨hc,|C|,fun q => (hC q).trans ?_⟩
  exact mul_le_mul (le_abs_self _) ((product_le_window q).trans (he q))
    (mul_nonneg (spaceWeight_labWeight.pos _).le (timeWeight_labWeight.pos _).le) (abs_nonneg _)

variable {ι : Type*} {l : Filter ι} {νs : ι → Measure Lab} {N : ι → ℝ}
  {w : Lab → ℝ} {σ : Measure Lab} {γ x A : ℝ}

theorem WeightedLimit.sampled [∀ i, IsFiniteMeasure (νs i)]
    (h : WeightedLimit νs l w σ) (hw : PositiveWeight w) (he : windowWeight ≤ w)
    (hn : SamplingScale νs N l) {F : (ℝ × ℝ) → ℝ} (hs : ContDiff ℝ ∞ F) (hk : HasCompactSupport F) :
    Tendsto (fun i => sampledResponse (νs i) (N i) F) l (𝓝 (commutatorReading σ F)) := by
  have hc := spacetimePacket_controlled he hs hk
  have ht := h.integrals hw hc
  obtain ⟨C,hC,hb⟩ := spacetimePacket_space hs hk
  have hd : Tendsto (fun i => sampledCorrelation (νs i) (N i) F -
      ∫ q, spacetimePacket F q ∂(νs i)) l (𝓝 0) := by
    refine squeeze_zero_norm' (.of_forall fun i => sampledCorrelation_bound (hn.pos i) (hn.zone i)
      hs.continuous hk hC hb (hc.integrable (h.finite i))) ?_
    simpa only [mul_zero] using hn.growth.const_mul (C*aliasMass)
  have hu : Tendsto (fun i => sampledCorrelation (νs i) (N i) F) l
      (𝓝 (∫ q, spacetimePacket F q ∂σ)) := by
    simpa only [sub_add_cancel,zero_add] using hd.add ht
  exact ((hu.sub ((continuous_conj.tendsto _).comp hu)).const_mul I).congr'
    (.of_forall fun i => (sampledResponse_eq (hn.pos i) hs.continuous hk).symm)

theorem WeightedLimit.frontSamples [∀ i, IsFiniteMeasure (νs i)]
    (h : WeightedLimit νs l w (continuum γ x A)) (hw : PositiveWeight w) (he : windowWeight ≤ w)
    (hn : SamplingScale νs N l) (hx : 0 < x) (hx' : x < 2) (hA : 0 ≤ A) :
    FrontSamples νs N l γ := by
  intro F hs hk hu
  have ht := h.sampled hw he hn hs hk
  rwa [continuum_spacelike hx hx' hA hs.continuous hk hu
    ((spacetimePacket_controlled he hs hk).integrable h.limiting)] at ht

variable {ν : ℕ → Measure Lab} [∀ i, IsFiniteMeasure (ν i)] {R : ℕ → ℝ} {v b D a d : ℝ}

theorem LatticeExperiment.spatial_weighted (h : LatticeExperiment ν R v b)
    (hb : b < 1) (hr : ∀ i, RowBound (ν i) (v*R i) D b) [IsFiniteMeasureOnCompacts σ]
    (hl : CompactLimit ν atTop σ) : WeightedLimit ν atTop spaceWeight σ := by
  obtain ⟨C,hc⟩ := h.spatial_bands hb hr
  have hg := row_growth (N := spatialScale v R) hr hb
  have hd := (hr 0).constant
  exact hl.weightedLimit spaceWeight_labWeight.toPositiveWeight
    (fun _ => spaceWeight_labWeight.integrable_finite _)
    (hg.spatial_tight (div_nonneg (by positivity) (sub_pos.mpr hb).le)
      (by linarith) (hc.vanishing spaceWeight_decay (by linarith)))

theorem LatticeExperiment.temporal_weighted (h : LatticeExperiment ν R v b)
    (hb : b < 2) (hh : HeatBounds ν R D b) (hγ : |γ| < 1)
    (ht : SoftThreshold ν γ) [IsFiniteMeasureOnCompacts σ]
    (hl : CompactLimit ν atTop σ) : WeightedLimit ν atTop endpointWeight σ := by
  obtain ⟨C,hc⟩ := h.temporal_bands hb hh
  exact hl.weightedLimit endpointWeight_labWeight.toPositiveWeight
    (fun _ => endpointWeight_labWeight.integrable_finite _)
    (endpointWeight_tight hh.growth (mul_nonneg (Real.exp_pos _).le hh.constant) hc hb ht hγ)

theorem LatticeExperiment.spatial_equivalence (h : LatticeExperiment ν R v b)
    (hb : b < 1) (hr : ∀ i, RowBound (ν i) (v*R i) D b)
    (hγ : |γ| ≤ 1) (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A)
    (hm : SpatialSamples ν (spatialScale v R) atTop (fun r => ↑(A * r^(-2*x)))) :
    CompactLimit ν atTop (continuum γ x A) ↔
      Threshold ν atTop γ ∧ FrontSamples ν (spatialScale v R) atTop γ := by
  have := continuum_finiteOnCompacts hx (by linarith) γ A
  constructor
  · intro hl
    exact ⟨hl.threshold (continuum_inside _ _ _),
      (h.spatial_weighted hb hr hl).frontSamples spaceWeight_labWeight.toPositiveWeight
        windowWeight_le_space (h.row_sampling (by linarith) hr) hx (by linarith) hA⟩
  · rintro ⟨ht,hf⟩
    exact (h.spatial hb hr ht hγ hf hx hx' hA hm).1.compactLimit
      spaceWeight_labWeight.toPositiveWeight

theorem LatticeExperiment.temporal_equivalence (h : LatticeExperiment ν R v b)
    (hb : b < 2) (hh : HeatBounds ν R D b) (hγ : |γ| < 1)
    (ha : 0 < a) (hd : 0 < d) (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A)
    (hm : TimeSamples ν atTop a d (fun t => A * ((1-γ^2) ^ (-x) * t ^ (-2*x)))) :
    CompactLimit ν atTop (continuum γ x A) ↔
      SoftThreshold ν γ ∧ FrontSamples ν (spatialScale v R) atTop γ := by
  have := continuum_finiteOnCompacts hx (by linarith) γ A
  constructor
  · intro hl
    have ht := hl.softThreshold hγ hx (by linarith) hA ha (by simpa using hm 0)
    exact ⟨ht,(h.temporal_weighted hb hh hγ ht hl).frontSamples
      endpointWeight_labWeight.toPositiveWeight windowWeight_le_endpoint
      (h.sampling hb hh.constant hh.total) hx (by linarith) hA⟩
  · rintro ⟨ht,hf⟩
    exact (h.temporal hb hh ht hγ hf ha hd hx hx' hA hm).1.compactLimit
      endpointWeight_labWeight.toPositiveWeight

end Quench
end
