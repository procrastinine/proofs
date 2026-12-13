module

public import Quench.Response.SignedData
public import Mathlib.Tactic.TFAE

/-!
# The universal quench criterion

The excitation threshold and the propagation front, joint spectral
convergence on compact tests, and locally uniform convergence to the
energy integral are equivalent. The equivalence also includes pointwise
data on a dense subset of the positive quadrant and the convergence
with weights used for sharp time endpoints.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace Quench

variable {ν : ℕ → Measure Lab} [∀ i, IsFiniteMeasure (ν i)] {R : ℕ → ℝ}
  {v b D γ x A a d : ℝ}

theorem energy_response_iff {ι : Type*} {νs : ι → Measure Lab} {N : ι → ℝ} {l : Filter ι}
    (hx : 0 < x) (hx' : x < 1) :
    ResponseLimit νs N l (fun y => A * energyCurve x γ y.1 y.2) ↔ QuenchLimit νs N l x γ A := by
  simp only [ResponseLimit,QuenchLimit,curve_eq_energy hx hx']

/-- Spatial normalization at positive separations. Only the threshold on
bounded momentum intervals is required. -/
theorem LatticeExperiment.spatial_criterion (h : LatticeExperiment ν R v b)
    (hb : b < 1) (hr : ∀ i, RowBound (ν i) (v*R i) D b)
    (hγ : |γ| ≤ 1) (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A)
    (hm : SpatialSamples ν (spatialScale v R) atTop (fun r => ↑(A * r^(-2*x)))) :
    List.TFAE [
      Threshold ν atTop γ ∧ FrontSamples ν (spatialScale v R) atTop γ,
      CompactLimit ν atTop (volume.withDensity (labDensity γ x A)),
      ResponseLimit ν (spatialScale v R) atTop (fun y => A * energyCurve x γ y.1 y.2),
      PositiveQuench ν (spatialScale v R) atTop x γ A,
      WeightedLimit ν atTop spaceWeight (continuum γ x A)] := by
  rw [← continuum_density γ hx hA]
  tfae_have 2 ↔ 1 := h.spatial_equivalence hb hr hγ hx hx' hA hm
  tfae_have 3 ↔ 1 := (energy_response_iff hx hx').trans
    (h.spatial_quench_iff hb hr hγ hx hx' hA hm)
  tfae_have 3 → 4 := fun hu => ((energy_response_iff hx hx').mp hu).positive hx hx'
  tfae_have 4 → 5 := fun hu => h.dense_spatial hb hr hγ hx hx' hA hm (hu.dense hx hx')
  tfae_have 5 → 2 := fun hu => hu.compactLimit spaceWeight_labWeight.toPositiveWeight
  tfae_finish

/-- Temporal normalization on a positive arithmetic progression. The soft
threshold ranges over all momenta. -/
theorem LatticeExperiment.temporal_criterion (h : LatticeExperiment ν R v b)
    (hb : b < 2) (hh : HeatBounds ν R D b) (hγ : |γ| < 1)
    (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A) (ha : 0 < a) (hd : 0 < d)
    (hm : TimeSamples ν atTop a d (fun t => A * ((1-γ^2) ^ (-x) * t ^ (-2*x)))) :
    List.TFAE [
      SoftThreshold ν γ ∧ FrontSamples ν (spatialScale v R) atTop γ,
      CompactLimit ν atTop (volume.withDensity (labDensity γ x A)),
      ResponseLimit ν (spatialScale v R) atTop (fun y => A * energyCurve x γ y.1 y.2),
      PositiveQuench ν (spatialScale v R) atTop x γ A,
      WeightedLimit ν atTop endpointWeight (continuum γ x A)] := by
  rw [← continuum_density γ hx hA]
  tfae_have 2 ↔ 1 := h.temporal_equivalence hb hh hγ ha hd hx hx' hA hm
  tfae_have 3 ↔ 1 := (energy_response_iff hx hx').trans
    (h.temporal_quench_iff hb hh hγ hx hx' hA ha hd hm)
  tfae_have 3 → 4 := fun hu => ((energy_response_iff hx hx').mp hu).positive hx hx'
  tfae_have 4 → 5 := fun hu => h.dense_temporal hb hh hγ hx hx' hA ha (by simpa using hm 0)
    (hu.dense hx hx')
  tfae_have 5 → 2 := fun hu => hu.compactLimit endpointWeight_labWeight.toPositiveWeight
  tfae_finish

end Quench
end
