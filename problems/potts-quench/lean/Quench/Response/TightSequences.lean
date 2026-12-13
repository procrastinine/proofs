module

public import Quench.Response.Scaling
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Extraction when mass can escape

A positive continuous integrable weight gives a locally finite measure.
If its integral stays bounded along a sequence, a further factor
1/(1+distance) makes the weighted sequence tight on any proper metric
space. A weak limit determines the original measure on compact tests.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

namespace Quench

variable {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

theorem finiteMeasure_firstCountable [Nonempty Ω] [SeparableSpace Ω] :
    FirstCountableTopology (FiniteMeasure Ω) := by
  constructor
  intro μ
  by_cases hu : μ = 0
  · subst μ
    have he : 𝓝 (0:FiniteMeasure Ω) = comap FiniteMeasure.mass (𝓝 0) := by
      apply le_antisymm
      · apply tendsto_iff_comap.mp
        simpa using (tendsto_id (x := 𝓝 (0:FiniteMeasure Ω))).mass
      · exact tendsto_id'.mp (FiniteMeasure.tendsto_zero_of_tendsto_zero_mass tendsto_comap)
    rw [he]
    infer_instance
  have he : 𝓝 μ = comap FiniteMeasure.normalize (𝓝 μ.normalize) ⊓
      comap FiniteMeasure.mass (𝓝 μ.mass) := by
    apply le_antisymm
    · obtain ⟨hn,hm⟩ := (FiniteMeasure.tendsto_normalize_iff_tendsto hu).mpr
        (tendsto_id (x := 𝓝 μ))
      exact le_inf (tendsto_iff_comap.mp hn) (tendsto_iff_comap.mp hm)
    exact tendsto_id'.mp ((FiniteMeasure.tendsto_normalize_iff_tendsto hu).mp
      ⟨tendsto_iff_comap.mpr inf_le_left,tendsto_iff_comap.mpr inf_le_right⟩)
  rw [he]
  infer_instance

theorem TightFamily.subsequence [Nonempty Ω] [SeparableSpace Ω] {ρ : ℕ → FiniteMeasure Ω}
    (h : TightFamily ρ) :
    ∃ σ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (ρ ∘ φ) atTop (𝓝 σ) := by
  have : FirstCountableTopology (FiniteMeasure Ω) := finiteMeasure_firstCountable
  obtain ⟨S,hS,hρ⟩ := h.compact
  obtain ⟨σ,_,φ,hφ,ht⟩ := hS.tendsto_subseq hρ
  exact ⟨σ,φ,hφ,ht⟩

def attenuate (x₀ : Ω) (w : Ω → ℝ) (x : Ω) := w x / (1 + dist x x₀)

variable {w : Ω → ℝ} {μ : Measure Ω} {ν : ℕ → Measure Ω} {B : ℝ}

omit [MeasurableSpace Ω] [BorelSpace Ω] in
theorem PositiveWeight.attenuate (hw : PositiveWeight w) (x₀ : Ω) :
    PositiveWeight (attenuate x₀ w) := by
  refine ⟨hw.continuous.div (by fun_prop) (fun _ => by positivity),
    fun x => div_pos (hw.pos x) (by positivity)⟩

omit [MeasurableSpace Ω] [BorelSpace Ω] in
theorem attenuate_le (hw : PositiveWeight w) (x₀ x : Ω) : attenuate x₀ w x ≤ w x :=
  div_le_self (hw.pos x).le (le_add_of_nonneg_right dist_nonneg)

theorem attenuate_integrable (hw : PositiveWeight w) (x₀ : Ω) (hi : Integrable w μ) :
    Integrable (attenuate x₀ w) μ := by
  refine hi.mono' (hw.attenuate x₀).continuous.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg ((hw.attenuate x₀).pos x).le]
  exact attenuate_le hw x₀ x

omit [BorelSpace Ω] in
theorem tilt_measure (hw : PositiveWeight w) (hi : Integrable w μ) {S : Set Ω}
    (hs : MeasurableSet S) :
    (tilt w μ hi : Measure Ω) S = ENNReal.ofReal (∫ x in S, w x ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ fun x => (hw.pos x).le)]
  exact withDensity_apply _ hs

theorem attenuate_tight [ProperSpace Ω] (x₀ : Ω) (hw : PositiveWeight w)
    (hi : ∀ i, Integrable w (ν i)) (hB : 0 < B) (hb : ∀ i, (∫ x, w x ∂ν i) ≤ B) :
    TightFamily (fun i => tilt (attenuate x₀ w) (ν i) (attenuate_integrable hw x₀ (hi i))) := by
  have ht := hw.attenuate x₀
  have hm := fun i => attenuate_integrable hw x₀ (hi i)
  constructor
  · refine ⟨B.toNNReal,fun i => ?_⟩
    rw [← ENNReal.coe_le_coe,FiniteMeasure.ennreal_mass,tilt_measure ht _ MeasurableSet.univ,
      setIntegral_univ]
    exact ENNReal.ofReal_le_ofReal ((integral_mono (hm i) (hi i) (attenuate_le hw x₀)).trans (hb i))
  intro ε hε
  have hp : 0 < (ε:ℝ) := by exact_mod_cast hε
  let K := Metric.closedBall x₀ (B / ε)
  have hk : IsCompact K := isCompact_closedBall _ _
  refine ⟨K,hk,fun i => ?_⟩
  rw [← ENNReal.coe_le_coe,FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,tilt_measure ht _
    hk.measurableSet.compl,← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (le_trans (setIntegral_mono_on (hm i).integrableOn
    ((hi i).const_mul ((ε:ℝ)/B)).integrableOn hk.measurableSet.compl ?_) ?_)
  · intro x hx
    have he : B / ε < dist x x₀ := lt_of_not_ge (fun h => hx (Metric.mem_closedBall.mpr h))
    have hh : B ≤ (ε:ℝ)*(1+dist x x₀) := by
      rw [mul_comm,← div_le_iff₀ hp]
      linarith
    rw [attenuate,div_le_iff₀ (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hB]
    nlinarith [mul_le_mul_of_nonneg_left hh (hw.pos x).le]
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left
      ((setIntegral_le_integral (hi i) (ae_of_all _ fun x => (hw.pos x).le)).trans (hb i))
      (by positivity)).trans_eq (div_mul_cancel₀ _ hB.ne')

end Quench
end
