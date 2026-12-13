module

public import Quench.Response.Bands
public import Quench.Response.Temporal

/-!
# The weight needed at a sharp time endpoint

A time interval with a sharp endpoint gives just one inverse power of energy.
The smooth spatial window gives two inverse powers of momentum. For the temporal
test we keep the larger of this product and the weight for the energy marginal,
so that a single weak limit controls both kinds of measurement.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology
open scoped NNReal ENNReal

namespace Quench

def windowWeight (q : Lab) := (1+|q.2|)⁻¹ * spaceWeight q

def endpointWeight (q : Lab) := max (timeWeight q) (windowWeight q)

theorem windowWeight_le_space : windowWeight ≤ spaceWeight := by
  intro q
  exact mul_le_of_le_one_left (spaceWeight_labWeight.pos q).le (inv_le_one_of_one_le₀ (by simp))

theorem windowWeight_decay : FrequencyDecay windowWeight 1 := by
  intro M hM q hq
  rw [windowWeight, Real.rpow_neg_one]
  refine mul_le_mul_of_nonneg_right (inv_anti₀ (zero_lt_one.trans_le hM) ?_)
    (spaceWeight_labWeight.pos _).le
  exact le_trans hq (le_add_of_nonneg_left zero_le_one)

theorem windowWeight_le_endpoint : windowWeight ≤ endpointWeight := fun _ => le_max_right _ _

theorem timeWeight_le_endpoint : timeWeight ≤ endpointWeight := fun _ => le_max_left _ _

theorem endpointWeight_labWeight : LabWeight endpointWeight := by
  have hc : Continuous windowWeight := by
    unfold windowWeight
    exact ((show Continuous (fun q : Lab => 1 + |q.2|) by fun_prop).inv₀ (fun q => by positivity)).mul
      spaceWeight_labWeight.continuous
  exact ⟨⟨timeWeight_labWeight.continuous.max hc, fun q =>
    (timeWeight_labWeight.pos q).trans_le (timeWeight_le_endpoint q)⟩,
    fun q => max_le (timeWeight_labWeight.upper q)
      ((windowWeight_le_space q).trans (spaceWeight_labWeight.upper q)),
    fun q => (min_le_right _ _).trans (timeWeight_le_endpoint q)⟩

theorem endpointWeight_le (ν : Measure Lab) (S : Set Lab) (hs : MeasurableSet S) :
    weighted endpointWeight ν S ≤ weighted timeWeight ν S + weighted windowWeight ν S := by
  simp only [weighted, withDensity_apply _ hs]
  have hm : Measurable (fun q => ENNReal.ofReal (timeWeight q)) :=
    timeWeight_labWeight.continuous.measurable.ennreal_ofReal
  rw [← lintegral_add_left hm]
  apply lintegral_mono
  intro p
  dsimp only
  rcases le_total (timeWeight p) (windowWeight p) with h | h
  · rw [endpointWeight, max_eq_right h]
    exact le_add_self
  · rw [endpointWeight, max_eq_left h]
    exact le_self_add

variable {ν : ℕ → Measure Lab} {R : ℕ → ℝ} {C D γ b : ℝ}

theorem endpointWeight_vanishing (hg : MarginalGrowth ν Prod.snd D b) (hD : 0 ≤ D)
    (h : BandBounds ν R C b) (hb : b < 2) :
    VanishingTails (fun n => weighted endpointWeight (ν n)) Prod.snd := by
  intro ε hε
  obtain ⟨M,hM,hm⟩ := hg.vanishing continuous_snd hD hb (ε/2) (half_pos hε)
  obtain ⟨P,_,hp⟩ := h.vanishing windowWeight_decay (by linarith) (ε/2) (half_pos hε)
  refine ⟨max M P, hM.trans (le_max_left _ _), ?_⟩
  filter_upwards [hm,hp] with n hn hn'
  have h₁ : outer Prod.snd (max M P) ⊆ outer Prod.snd M :=
    fun q hx => (le_max_left M P).trans (show max M P ≤ |q.2| from hx)
  have h₂ : outer Prod.snd (max M P) ⊆ outer Prod.snd P :=
    fun q hx => (le_max_right M P).trans (show max M P ≤ |q.2| from hx)
  refine (endpointWeight_le _ _ (outer_measurable continuous_snd _)).trans
    ((add_le_add ((measure_mono h₁).trans hn) ((measure_mono h₂).trans hn')).trans_eq ?_)
  rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

theorem endpointWeight_mass (hg : MarginalGrowth ν Prod.snd D b) (hD : 0 ≤ D)
    (h : BandBounds ν R C b) (hb : b < 2) (i : ℕ) :
    weighted endpointWeight (ν i) univ ≤ ENNReal.ofReal
      ((D+D*2^b*(1-2^(b-2))⁻¹)+(D+tailFactor C (b-1-1))) := by
  have hv := h.tail windowWeight_decay (by linarith) i 0 (by simpa using h.scale i)
  rw [pow_zero, pow_zero, mul_one] at hv
  let U := {q : Lab | |q.2| ≤ 1}
  have hm : MeasurableSet U := measurableSet_le continuous_snd.abs.measurable measurable_const
  have hu : weighted windowWeight (ν i) U ≤ ENNReal.ofReal D := by
    refine (weighted_le _ hm (fun q _ => (windowWeight_le_space q).trans
      (spaceWeight_labWeight.upper q))).trans ?_
    simpa [U] using hg i 1 le_rfl
  have hsub : univ ⊆ U ∪ outer Prod.snd 1 := fun q _ => le_total |q.2| 1
  have h₁ := tailFactor_nonneg h.constant (by linarith : b-1-1 < 0)
  have h₂ := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2)
    (sub_neg.mpr hb))
  rw [ENNReal.ofReal_add (by positivity) (add_nonneg hD h₁), ENNReal.ofReal_add hD h₁]
  exact (endpointWeight_le _ _ .univ).trans (add_le_add (hg.mass continuous_snd hD hb i)
    (((measure_mono hsub).trans (measure_union_le _ _)).trans (add_le_add hu hv)))

theorem endpointWeight_tight [∀ n, IsFiniteMeasure (ν n)]
    (hg : MarginalGrowth ν Prod.snd D b) (hD : 0 ≤ D)
    (h : BandBounds ν R C b) (hb : b < 2) (ht : SoftThreshold ν γ) (hγ : |γ| < 1) :
    TightFamily (fun n => tilt endpointWeight (ν n)
      (endpointWeight_labWeight.integrable_finite (ν n))) := by
  have he := endpointWeight_vanishing hg hD h hb
  exact tight_of_tails (endpointWeight_mass hg hD h hb)
    (ht.momentum_tail hγ endpointWeight_labWeight he) he

/-- The temporal test with the unit-interval band estimate permits probes with
a sharp time endpoint. -/
theorem temporal_endpoint_limit [∀ n, IsFiniteMeasure (ν n)]
    (hh : HeatBounds ν R D b) (h : BandBounds ν R C b)
    (hb : b < 2) (ht : SoftThreshold ν γ) (hγ : |γ| < 1)
    (hf : LimitingFront ν atTop γ) {x A a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hx : 0 < x) (hx' : x < 2) (hA : 0 ≤ A)
    (hm : TimeSamples ν atTop a d (fun t => A * ((1-γ^2) ^ (-x) * t ^ (-2*x)))) :
    WeightedLimit ν atTop endpointWeight (continuum γ x A) :=
  temporal_power_scaling ht.threshold hf endpointWeight_labWeight timeWeight_le_endpoint hγ
    (fun i => endpointWeight_labWeight.integrable_finite (ν i))
    (endpointWeight_tight hh.growth (mul_nonneg (Real.exp_pos _).le hh.constant) h hb ht hγ)
    ha hd hx hx' hA hm

end Quench
end
