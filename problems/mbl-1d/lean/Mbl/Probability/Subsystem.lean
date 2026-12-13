module

public import Mbl.Probability.Projection
public import Mbl.Probability.Restriction
public import Mathlib.Probability.ConditionalProbability

/-!
# Event estimates on selected fields

A uniform estimate for all laws satisfying the conditional interval
bound can be used inside any event fixed by the selected fields. The
event probability remains as a factor even when the interior and exterior
are dependent. The subsystem event need not be measurable.
-/

@[expose] public section
noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Mbl.Probability

variable {I J : Type*} [DecidableEq I] [DecidableEq J]
    {μ : Measure (I → ℝ)} {i : I} {q : ℝ → ℝ≥0∞} {ρ β : ℝ} {B : Set (I → ℝ)}

lemma ConditionalBound.smul (hi : ConditionalBound μ i q) (c : ℝ≥0∞) :
    ConditionalBound (c • μ) i q := by
  obtain ⟨K,hK,he⟩ := hi
  refine ⟨K, ?_, ?_⟩
  · rw [ae_iff, smul_apply, ae_iff.mp hK, smul_zero]
  · intro S hS
    rw [smul_apply, lintegral_smul_measure, he S hS]

lemma ConditionalBound.cond (hi : ConditionalBound μ i q)
    (hB : MeasurableSet B) (hfix : ∀ x t, update x i t ∈ B ↔ x ∈ B) :
    ConditionalBound (ProbabilityTheory.cond μ B) i q :=
  (hi.restrict hB hfix).smul (μ B)⁻¹

variable [IsFiniteMeasure μ]

theorem conditional_subsystem (σ : J ↪ I)
    (hμ : ∀ j, ConditionalBound μ (σ j) (powerLaw ρ β)) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β)
    (hB : MeasurableSet B) (hn : μ B ≠ 0)
    (hfix : ∀ x j t, update x (σ j) t ∈ B ↔ x ∈ B) (j : J) :
    ConditionalBound ((ProbabilityTheory.cond μ B).map (fun x => x ∘ σ)) j (powerLaw ρ β) := by
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ B) := cond_isProbabilityMeasure hn
  have hf : Measurable (fun x : I → ℝ => x ∘ σ) :=
    Measurable.of_eval fun k => measurable_pi_apply (σ k)
  have h := ((hμ j).cond hB (fun x => hfix x j)).projection (j := j) hρ hβ one_pos hf
    (fun x t => ?_) (fun x s t => ?_)
  · simpa only [Real.one_rpow, div_one] using h
  · ext k
    by_cases h : k = j
    · subst k
      simp [eraseField]
    · simp only [eraseField, update_of_ne h, comp_apply, update_of_ne (σ.injective.ne h)]
  · simp only [comp_apply, update_self, one_mul, le_refl]

/-- A law-uniform bound on a subchain is still valid conditional on any
event unchanged by every selected coordinate resampling. -/
theorem subsystem_bound (σ : J ↪ I)
    (hμ : ∀ j, ConditionalBound μ (σ j) (powerLaw ρ β)) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β)
    (hB : MeasurableSet B) (hfix : ∀ x j t, update x (σ j) t ∈ B ↔ x ∈ B)
    {S : Set (J → ℝ)} {C : ℝ≥0∞}
    (h : ∀ (ν : Measure (J → ℝ)) [IsProbabilityMeasure ν],
      (∀ j, ConditionalBound ν j (powerLaw ρ β)) → ν S ≤ C) :
    μ ({x | x ∘ σ ∈ S} ∩ B) ≤ C * μ B := by
  by_cases hn : μ B = 0
  · exact (measure_mono Set.inter_subset_right).trans (hn.le.trans bot_le)
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ B) := cond_isProbabilityMeasure hn
  have hf : Measurable (fun x : I → ℝ => x ∘ σ) :=
    Measurable.of_eval fun k => measurable_pi_apply (σ k)
  have hν : IsProbabilityMeasure ((ProbabilityTheory.cond μ B).map (fun x => x ∘ σ)) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr (by infer_instance)
  rw [Set.inter_comm, ← cond_mul_eq_inter hB]
  exact mul_le_mul_left ((Measure.le_map_apply hf.aemeasurable S).trans
    (h _ (conditional_subsystem σ hμ hρ hβ hB hn hfix))) _

end Mbl.Probability
