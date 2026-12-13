module

public import Quench.Response.SparseReadings

/-!
# A countable set of quench measurements

Positive rational observation times and reciprocal integer momenta
are enough for the full criterion under either equilibrium calibration.
The accumulation of the momenta at zero replaces density in momentum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology

namespace Quench

def GridReadings {ι : Type*} (ν : ι → Measure Lab) (N : ι → ℝ) (l : Filter ι)
    (x γ A : ℝ) : Prop :=
  ∀ n : ℕ, ∀ s : ℚ, 0 < s → Observed ν N l x γ A (1/((n:ℝ)+1)) s

variable {ν : ℕ → Measure Lab} [∀ i, IsFiniteMeasure (ν i)] {R : ℕ → ℝ}
  {v b D x γ A a d : ℝ}

omit [∀ i, IsFiniteMeasure (ν i)] in
theorem QuenchLimit.grid (h : QuenchLimit ν (spatialScale v R) atTop x γ A)
    (hx : 0 < x) (hx' : x < 1) : GridReadings ν (spatialScale v R) atTop x γ A :=
  fun _ _ _ => ((energy_response_iff hx hx').mpr h).at _

theorem LatticeExperiment.spatial_grid (h : LatticeExperiment ν R v b)
    (hb : b < 1) (hr : ∀ i, RowBound (ν i) (v*R i) D b)
    (hγ : |γ| ≤ 1) (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A) :
    GridReadings ν (spatialScale v R) atTop x γ A ↔ QuenchLimit ν (spatialScale v R) atTop x γ A := by
  obtain ⟨B,c,V,hp⟩ := h.propagation
  exact ⟨fun hg => (sparse_quench_iff spaceWeight_labWeight.toPositiveWeight windowWeight_le_space
    (h.row_sampling (by linarith) hr) h.spatial_diverges hp
    (fun _ => spaceWeight_labWeight.integrable_finite _) (h.space_tight hb hr) hγ hx hx' hA).mp
      (Determining.grid hg),fun hq => hq.grid hx hx'⟩

theorem LatticeExperiment.temporal_grid (h : LatticeExperiment ν R v b)
    (hb : b < 2) (hh : HeatBounds ν R D b)
    (hγ : |γ| ≤ 1) (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A) :
    GridReadings ν (spatialScale v R) atTop x γ A ↔ QuenchLimit ν (spatialScale v R) atTop x γ A := by
  obtain ⟨B,c,V,hp⟩ := h.propagation
  exact ⟨fun hg => (sparse_quench_iff windowWeight_positive le_rfl
    (h.sampling hb hh.constant hh.total) h.spatial_diverges hp
    (fun _ => windowWeight_finite _) (h.time_tight hb hh) hγ hx hx' hA).mp
      (Determining.grid hg),fun hq => hq.grid hx hx'⟩

theorem LatticeExperiment.spatial_grid_criterion (h : LatticeExperiment ν R v b)
    (hb : b < 1) (hr : ∀ i, RowBound (ν i) (v*R i) D b)
    (hγ : |γ| ≤ 1) (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A)
    (hm : SpatialSamples ν (spatialScale v R) atTop (fun r => ↑(A * r^(-2*x)))) :
    GridReadings ν (spatialScale v R) atTop x γ A ↔
      Threshold ν atTop γ ∧ FrontSamples ν (spatialScale v R) atTop γ :=
  (h.spatial_grid hb hr hγ hx hx' hA).trans (h.spatial_quench_iff hb hr hγ hx hx' hA hm)

theorem LatticeExperiment.temporal_grid_criterion (h : LatticeExperiment ν R v b)
    (hb : b < 2) (hh : HeatBounds ν R D b) (hγ : |γ| < 1)
    (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A) (ha : 0 < a) (hd : 0 < d)
    (hm : TimeSamples ν atTop a d (fun t => A * ((1-γ^2) ^ (-x) * t ^ (-2*x)))) :
    GridReadings ν (spatialScale v R) atTop x γ A ↔
      SoftThreshold ν γ ∧ FrontSamples ν (spatialScale v R) atTop γ :=
  (h.temporal_grid hb hh hγ.le hx hx' hA).trans (h.temporal_quench_iff hb hh hγ hx hx' hA ha hd hm)

end Quench
end
