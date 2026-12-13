module

public import Quench.Response.SpectralResidual

/-!
# One heat measurement suffices in the converse

The spatial window suppresses high momentum even if low-energy modes
escape to arbitrarily large momentum. This gives tightness before any
threshold assumption. A single normalization then determines the full
spectrum from dense pointwise quench data.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Quench

variable {ν : ℕ → Measure Lab} {R : ℕ → ℝ} {b C D v γ x A a d : ℝ}

theorem MarginalGrowth.window_tails (hg : MarginalGrowth ν Prod.snd D b)
    (he : VanishingTails (fun i => weighted windowWeight (ν i)) Prod.snd) :
    VanishingTails (fun i => weighted windowWeight (ν i)) Prod.fst := by
  intro ε hε
  obtain ⟨M,hM,hm⟩ := he (ε/2) (half_pos hε)
  have hm' : 0 < M := zero_lt_one.trans_le hM
  have ht : Tendsto (fun P : ℝ => P⁻¹^2 * (D*M^b)) atTop (𝓝 0) := by
    simpa only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul] using
      (tendsto_inv_atTop_zero.pow 2).mul_const (D*M^b)
  obtain ⟨P,hP,hp⟩ := ((eventually_ge_atTop 1).and
    (ht.eventually (gt_mem_nhds (half_pos hε)))).exists
  let S := outer Prod.fst P ∩ {q : Lab | |q.2| ≤ M}
  have hs : MeasurableSet S := (outer_measurable continuous_fst P).inter
    (measurableSet_le continuous_snd.abs.measurable measurable_const)
  have hsub : outer Prod.fst P ⊆ outer Prod.snd M ∪ S := by
    intro q hq
    rcases le_total M |q.2| with h|h
    · exact Or.inl h
    · exact Or.inr ⟨hq,h⟩
  refine ⟨P,hP,?_⟩
  filter_upwards [hm] with i hi
  have hb : weighted windowWeight (ν i) S ≤ ENNReal.ofReal (ε/2) := by
    refine (weighted_le (ν i) hs (fun q hq => (windowWeight_le_space q).trans
      (softWeight_large (zero_lt_one.trans_le hP) hq.1))).trans ?_
    refine (mul_le_mul_right ((measure_mono inter_subset_right).trans (hg i M hM)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hp.le
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans ((add_le_add hi hb).trans_eq ?_)
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le,add_halves]

theorem windowWeight_finite (μ : Measure Lab) [IsFiniteMeasure μ] : Integrable windowWeight μ :=
  windowWeight_integrable (spaceWeight_labWeight.integrable_finite μ) windowWeight_le_space

variable [∀ i, IsFiniteMeasure (ν i)]

theorem windowWeight_tight (hg : MarginalGrowth ν Prod.snd D b) (hD : 0 ≤ D)
    (h : BandBounds ν R C b) (hb : b < 2) :
    TightFamily (fun n => tilt windowWeight (ν n) (windowWeight_finite (ν n))) := by
  have he := h.vanishing windowWeight_decay (by linarith)
  refine tight_of_tails (fun i => le_trans ?_ (endpointWeight_mass hg hD h hb i))
    (hg.window_tails he) he
  have hu : weighted windowWeight (ν i) ≤ weighted endpointWeight (ν i) :=
    withDensity_mono (ae_of_all _ fun q => ENNReal.ofReal_le_ofReal (windowWeight_le_endpoint q))
  exact hu univ

theorem LatticeExperiment.time_tight (h : LatticeExperiment ν R v b)
    (hb : b < 2) (hh : HeatBounds ν R D b) :
    TightFamily (fun n => tilt windowWeight (ν n) (windowWeight_finite (ν n))) := by
  obtain ⟨C,hc⟩ := h.temporal_bands hb hh
  exact windowWeight_tight hh.growth (mul_nonneg (Real.exp_pos _).le hh.constant) hc hb

theorem LatticeExperiment.dense_upper (h : LatticeExperiment ν R v b)
    (hb : b < 2) (hh : HeatBounds ν R D b) (hγ : |γ| < 1)
    (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A) (ha : 0 < a)
    (hu : ReadingUpper ν atTop (heatProbe a) (continuum γ x A))
    (hq : DenseQuench ν (spatialScale v R) atTop x γ A) :
    WeightedLimit ν atTop windowWeight (continuum γ x A) := by
  obtain ⟨B,c,V,hp⟩ := h.propagation
  exact hq.of_reading windowWeight_positive le_rfl (h.sampling hb hh.constant hh.total)
    h.spatial_diverges hp (fun _ => windowWeight_finite _) (h.time_tight hb hh) hγ.le hx hx' hA
    ⟨by fun_prop,fun _ => Real.exp_pos _⟩
    (fun i => (heatProbe_controlled (le_refl timeWeight) ha).integrable
      (timeWeight_labWeight.integrable_finite _))
    (continuum_heat_integrable hγ hx (by linarith) A ha) hu

/-- With one saturated heat sample, dense pointwise quench convergence already
forces the full joint spectrum and tightness of the low-energy momentum tail. -/
theorem LatticeExperiment.dense_temporal (h : LatticeExperiment ν R v b)
    (hb : b < 2) (hh : HeatBounds ν R D b) (hγ : |γ| < 1)
    (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A) (ha : 0 < a)
    (hm : Tendsto (fun i => ∫ q, heatProbe a q ∂ν i) atTop
      (𝓝 (A * ((1-γ^2) ^ (-x) * a ^ (-2*x)))))
    (hq : DenseQuench ν (spatialScale v R) atTop x γ A) :
    WeightedLimit ν atTop endpointWeight (continuum γ x A) := by
  have hu : ReadingUpper ν atTop (heatProbe a) (continuum γ x A) := by
    apply ReadingUpper.of_tendsto
    rwa [continuum_heat hγ hx hA ha]
  have ht := (h.dense_upper hb hh hγ hx hx' hA ha hu hq).compactLimit windowWeight_positive
  have := continuum_finiteOnCompacts hx (by linarith) γ A
  exact h.temporal_weighted hb hh hγ (ht.softThreshold hγ hx (by linarith) hA ha hm) ht

theorem LatticeExperiment.temporal_quench_iff (h : LatticeExperiment ν R v b)
    (hb : b < 2) (hh : HeatBounds ν R D b) (hγ : |γ| < 1)
    (hx : 0 < x) (hx' : x < 1) (hA : 0 ≤ A) (ha : 0 < a) (hd : 0 < d)
    (hm : TimeSamples ν atTop a d (fun t => A * ((1-γ^2) ^ (-x) * t ^ (-2*x)))) :
    QuenchLimit ν (spatialScale v R) atTop x γ A ↔
      SoftThreshold ν γ ∧ FrontSamples ν (spatialScale v R) atTop γ := by
  constructor
  · intro hq
    exact (h.temporal_equivalence hb hh hγ ha hd hx hx' hA hm).mp
      ((h.dense_temporal hb hh hγ hx hx' hA ha (by simpa using hm 0) hq.dense).compactLimit
        endpointWeight_labWeight.toPositiveWeight)
  · rintro ⟨ht,hf⟩
    exact (h.temporal hb hh ht hγ hf ha hd hx hx' hA hm).2

end Quench
end
