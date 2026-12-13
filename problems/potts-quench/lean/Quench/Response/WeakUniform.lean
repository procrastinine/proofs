module

public import Quench.Response.Scaling
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniformity in a compact family of probes

A single weighted weak limit suffices for a whole family of probes, provided
the probes are jointly continuous and satisfy the same bound on each compact
parameter set. Weak convergence controls the tails after weighting, even when
the limit measure has infinite unweighted mass.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Metric
open scoped NNReal ENNReal

namespace Quench

variable {ι P : Type*} {l : Filter ι}

private theorem compact_tail {ρ : ι → FiniteMeasure Lab} {σ : FiniteMeasure Lab}
    (ht : Tendsto ρ l (𝓝 σ)) {δ : ℝ} (hd : 0 < δ) :
    ∃ K : Set Lab, IsCompact K ∧ (σ : Measure Lab).real Kᶜ ≤ δ ∧
      ∀ᶠ i in l, (ρ i : Measure Lab).real Kᶜ ≤ δ := by
  obtain ⟨K,hK,hb⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton (μ := (σ : Measure Lab)))
      (ENNReal.ofReal (δ/2)) (ENNReal.ofReal_pos.mpr (half_pos hd))
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : Lab)
  have hs : (σ : Measure Lab) (ball 0 r)ᶜ < ENNReal.ofReal δ :=
    ((measure_mono (compl_subset_compl.mpr hr)).trans (hb _ rfl)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hd).mpr (half_lt_self hd))
  have he := eventually_lt_of_limsup_lt
    ((FiniteMeasure.limsup_measure_closed_le_of_tendsto ht
      (isOpen_ball (x := (0 : Lab)) (ε := r)).isClosed_compl).trans_lt hs)
  have hsub : (closedBall (0 : Lab) r)ᶜ ⊆ (ball 0 r)ᶜ :=
    compl_subset_compl.mpr ball_subset_closedBall
  exact ⟨_, isCompact_closedBall 0 r,
    ENNReal.toReal_le_of_le_ofReal hd.le ((measure_mono hsub).trans hs.le),
    he.mono fun _ hi => ENNReal.toReal_le_of_le_ofReal hd.le ((measure_mono hsub).trans hi.le)⟩

private theorem oscillation (ρ : FiniteMeasure Lab) {g h : Lab → ℂ}
    (hg : Continuous g) (hh : Continuous h)
    {C δ M : ℝ} (hC : 0 ≤ C) (hd : 0 < δ)
    (bg : ∀ q, ‖g q‖ ≤ C) (bh : ∀ q, ‖h q‖ ≤ C)
    {K : Set Lab} (hK : IsCompact K) (hsmall : ∀ q ∈ K, dist (g q) (h q) < δ)
    (hm : (ρ.mass : ℝ) ≤ M) (he : (ρ : Measure Lab).real Kᶜ ≤ δ) :
    dist (∫ q, g q ∂(ρ : Measure Lab)) (∫ q, h q ∂(ρ : Measure Lab)) ≤ (M + 2*C) * δ := by
  have hi : Integrable g (ρ : Measure Lab) :=
    (integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all _ bg)
  have hj : Integrable h (ρ : Measure Lab) :=
    (integrable_const C).mono' hh.aestronglyMeasurable (ae_of_all _ bh)
  have hk := hK.measurableSet.compl
  have hb : Integrable (Kᶜ.indicator fun _ => 2*C) (ρ : Measure Lab) :=
    (integrable_const _).indicator hk
  rw [dist_eq_norm, ← integral_sub hi hj]
  refine (norm_integral_le_of_norm_le ((integrable_const δ).add hb)
    (ae_of_all _ fun q => ?_)).trans ?_
  · simp only [Pi.add_apply]
    by_cases hq : q ∈ K
    · rw [indicator_of_notMem (notMem_compl_iff.mpr hq), add_zero, ← dist_eq_norm]
      exact (hsmall q hq).le
    · rw [indicator_of_mem (mem_compl hq)]
      exact (norm_sub_le _ _).trans (by have := bg q; have := bh q; linarith)
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hb, integral_const, integral_indicator_const _ hk,
      smul_eq_mul, smul_eq_mul, measureReal_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
    nlinarith [mul_le_mul_of_nonneg_right hm hd.le, mul_le_mul_of_nonneg_right he hC]

variable [UniformSpace P] [WeaklyLocallyCompactSpace P]

private theorem uniform_probes {ρ : ι → FiniteMeasure Lab} {σ : FiniteMeasure Lab}
    (ht : Tendsto ρ l (𝓝 σ)) {H : Set P} (hH : IsCompact H)
    {g : P → Lab → ℂ} (hg : Continuous (Function.uncurry g)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ y ∈ H, ∀ q, ‖g y q‖ ≤ C) :
    TendstoUniformlyOn (fun i y => ∫ q, g y q ∂(ρ i : Measure Lab))
      (fun y => ∫ q, g y q ∂(σ : Measure Lab)) l H := by
  have hc (y : P) : Continuous (g y) := hg.comp (continuous_const.prodMk continuous_id)
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hH,
    Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε y hy
  let M : ℝ := σ.mass + (1 : ℝ)
  let δ := ε / (4*(M+2*C))
  have hm : (σ.mass : ℝ) < M := by unfold M; linarith
  have hM := lt_of_le_of_lt σ.mass.coe_nonneg hm
  have hd : 0 < δ := by unfold δ; positivity
  have hmd : (M+2*C)*δ = ε/4 := by
    have hp : 0 < M+2*C := by positivity
    unfold δ
    field_simp
  obtain ⟨K,hK,hKσ,hKρ⟩ := compact_tail ht hd
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hgui := Continuous.tendstoUniformly (fun z : P => fun q : K => g z q.val)
    (hg.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) y
  let B := {z : P | ∀ q : K, dist (g y q) (g z q) < δ}
  have hB : B ∈ 𝓝 y := Metric.tendstoUniformly_iff.mp hgui _ hd
  have hmass : Tendsto (fun i => ((ρ i).mass : ℝ)) l (𝓝 (σ.mass : ℝ)) :=
    (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).continuousAt.tendsto.comp ht
  have hp : Tendsto (fun i => ∫ q, g y q ∂(ρ i : Measure Lab)) l
      (𝓝 (∫ q, g y q ∂(σ : Measure Lab))) :=
    (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp ht
      (BoundedContinuousFunction.ofNormedAddCommGroup _ (hc y) C (hb y hy))
  refine ⟨H ∩ B, inter_mem_nhdsWithin _ hB, ?_⟩
  filter_upwards [hKρ,hmass.eventually_lt_const hm,Metric.tendsto_nhds.mp hp _ (half_pos hε)]
    with i hi hmi hpi
  rintro z ⟨hz',hz⟩
  have hsmall (q : Lab) (hq : q ∈ K) : dist (g y q) (g z q) < δ := hz ⟨q,hq⟩
  have hs := oscillation σ (hc y) (hc z) hC hd (hb y hy) (hb z hz') hK hsmall hm.le hKσ
  have hr := oscillation (ρ i) (hc y) (hc z) hC hd (hb y hy) (hb z hz') hK hsmall hmi.le hi
  rw [dist_comm] at hs hpi
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt hs hpi) hr).trans_eq
      (by rw [hmd]; ring))

/-- Uniform weak convergence of jointly continuous probes under a common weight bound. -/
theorem WeightedLimit.uniform {ν : ι → Measure Lab} {w : Lab → ℝ} {σ : Measure Lab}
    (h : WeightedLimit ν l w σ) (hw : PositiveWeight w)
    {H : Set P} (hH : IsCompact H) {F : P → Lab → ℂ}
    (hc : Continuous (Function.uncurry F)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ y ∈ H, ∀ q, ‖F y q‖ ≤ C * w q) :
    TendstoUniformlyOn (fun i y => ∫ q, F y q ∂ν i)
      (fun y => ∫ q, F y q ∂σ) l H := by
  let g := fun y q => (w q)⁻¹ • F y q
  have hg : Continuous (Function.uncurry g) :=
    ((hw.continuous.comp continuous_snd).inv₀ (fun p => (hw.pos p.2).ne')).smul hc
  have hbg (y) (hy : y ∈ H) (q : Lab) : ‖g y q‖ ≤ C := by
    rw [show g y q = (w q)⁻¹ • F y q from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hw.pos q).le), inv_mul_le_iff₀ (hw.pos q), mul_comm]
    exact hb y hy q
  simpa only [g, ← integral_untilt hw, hw.untilt_tilt] using
    uniform_probes h.tends hH hg hC hbg

end Quench
end
