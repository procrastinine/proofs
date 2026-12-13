module

public import Quench.Response.Sublinear

/-!
# Spatially calibrated quench data determine the joint spectrum

The spatial measurement is required only on the positive half-line.
Its value at zero separation may be singular. The row bound controls
precisely the term that these measurements could otherwise miss.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal

namespace Quench

variable {ν : ℕ → Measure Lab} {R : ℕ → ℝ} {ρ : Measure Lab} {l : Filter ℕ}
  {v b D x γ A : ℝ}

theorem continuum_spatial_packet (hx : 0 < x) (hx' : x < 2) (hA : 0 ≤ A)
    (hi : Integrable spaceWeight (continuum γ x A)) {f : ℝ → ℝ} (hf : NullTest f) :
    (∫ q, packet f q.1 ∂continuum γ x A) = ∫ X, (f X:ℂ) * ↑(A * X^(-2*x)) := by
  let μ := ENNReal.ofReal A • powerSpectrum x
  have hμ : Integrable weight μ :=
    (powerSpectrum_integrable hx hx').smul_measure ENNReal.ofReal_ne_top
  have hc := (powerSpectrum_front hx hx').smul (ENNReal.ofReal A)
  have hs : Spacelike μ := (spacelike_iff_front hμ).mpr hc
  have hp : Integrable (softWeight ∘ momentum) μ :=
    hi.comp_measurable (laboratory_continuous _).measurable
  rw [continuum,integral_map (laboratory_continuous _).aemeasurable
    (show Continuous (fun q : Lab => packet f q.1) from
      hf.packet_continuous.comp continuous_fst).aestronglyMeasurable]
  refine (hs.spatialData hp _ hf).trans ?_
  apply integral_congr_ae
  refine ae_of_all _ fun X => ?_
  by_cases hX : f X = 0
  · simp [hX]
  have hX' : 0 < X := hf.positive (subset_closure hX)
  simp only [diagonal,transform_real,← hc.autocorrelation_eq hμ one_pos,
    μ,autocorrelation_smul _ _ _ _ hA,autocorrelation_power hx one_pos hX']

theorem SpatialTests.contact [l.NeBot]
    (h : SpatialTests ν l (fun r => ↑(A * r^(-2*x))))
    (hw : WeightedLimit ν l spaceWeight (continuum γ x A + ρ))
    (hx : 0 < x) (hx' : x < 2) (hA : 0 ≤ A) : SpatialContact ρ := by
  intro f hf
  have hc := spatial_packet_controlled hf (le_refl spaceWeight)
  have he := tendsto_nhds_unique (hw.integrals spaceWeight_labWeight.toPositiveWeight hc) (h f hf)
  have hi := hw.limiting.left_of_add_measure
  have hj := hw.limiting.right_of_add_measure
  rw [integral_add_measure (hc.integrable hi) (hc.integrable hj),
    continuum_spatial_packet hx hx' hA hi hf] at he
  exact add_left_cancel (he.trans (add_zero _).symm)

variable [∀ i, IsFiniteMeasure (ν i)]

theorem LatticeExperiment.space_tight (h : LatticeExperiment ν R v b)
    (hb : b < 1) (hr : ∀ i, RowBound (ν i) (v*R i) D b) :
    TightFamily (fun i => tilt spaceWeight (ν i)
      (spaceWeight_labWeight.integrable_finite (ν i))) := by
  obtain ⟨C,hc⟩ := h.spatial_bands hb hr
  have hg := row_growth (N := spatialScale v R) hr hb
  have hd := (hr 0).constant
  exact hg.spatial_tight (div_nonneg (by positivity) (sub_pos.mpr hb).le)
    (by linarith) (hc.vanishing spaceWeight_decay (by linarith))

theorem LatticeExperiment.dense_spatial (h : LatticeExperiment ν R v b)
    (hb : b < 1) (hr : ∀ i, RowBound (ν i) (v*R i) D b)
    (hγ : |γ| ≤ 1) (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A)
    (hm : SpatialSamples ν (spatialScale v R) atTop (fun r => ↑(A * r^(-2*x))))
    (hq : DenseQuench ν (spatialScale v R) atTop x γ A) :
    WeightedLimit ν atTop spaceWeight (continuum γ x A) := by
  obtain ⟨B,c,V,hp⟩ := h.propagation
  have hn := h.row_sampling (by linarith) hr
  refine hq.identify spaceWeight_labWeight.toPositiveWeight windowWeight_le_space hn
    h.spatial_diverges hp (fun _ => spaceWeight_labWeight.integrable_finite _) (h.space_tight hb hr)
    hγ hx hx' hA ?_
  intro l _ hl ρ hw
  have hρ := ((hm.spatialTests hn).mono hl).contact hw hx (by linarith) hA
  have hg := row_growth (N := spatialScale v R) hr hb
  have hd := (hr 0).constant
  exact hρ.zero hw.limiting.right_of_add_measure
    (hg.sublinear (div_nonneg (by positivity) (sub_pos.mpr hb).le) hb hw (Measure.le_add_left le_rfl))

theorem LatticeExperiment.spatial_quench_iff (h : LatticeExperiment ν R v b)
    (hb : b < 1) (hr : ∀ i, RowBound (ν i) (v*R i) D b)
    (hγ : |γ| ≤ 1) (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A)
    (hm : SpatialSamples ν (spatialScale v R) atTop (fun r => ↑(A * r^(-2*x)))) :
    QuenchLimit ν (spatialScale v R) atTop x γ A ↔
      Threshold ν atTop γ ∧ FrontSamples ν (spatialScale v R) atTop γ := by
  constructor
  · intro hq
    exact (h.spatial_equivalence hb hr hγ hx hx' hA hm).mp
      ((h.dense_spatial hb hr hγ hx hx' hA hm hq.dense).compactLimit
        spaceWeight_labWeight.toPositiveWeight)
  · rintro ⟨ht,hf⟩
    exact (h.spatial hb hr ht hγ hf hx hx' hA hm).2

end Quench
end
