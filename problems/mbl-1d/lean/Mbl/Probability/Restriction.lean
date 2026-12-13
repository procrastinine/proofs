module

public import Mbl.Probability.PowerLaw

/-!
# Resampling inside an event determined by the other fields

Restricting a law to an event unchanged by the coordinate update preserves
the same resampling identity. There is no division by the event probability,
so this also applies to null events.
-/

@[expose] public section
noncomputable section

open Function MeasureTheory
open scoped ENNReal

namespace Mbl.Probability

variable {I : Type*} [DecidableEq I] {μ : Measure (I → ℝ)}
  {i : I} {q : ℝ → ℝ≥0∞}

/-- An invariant event can be kept throughout a sequence of conditional
estimates. -/
lemma ConditionalBound.restrict (hi : ConditionalBound μ i q) {B : Set (I → ℝ)}
    (hB : MeasurableSet B) (hfix : ∀ x t, update x i t ∈ B ↔ x ∈ B) :
    ConditionalBound (μ.restrict B) i q := by
  obtain ⟨K, hK, hid⟩ := hi
  refine ⟨K, ae_restrict_of_ae hK, ?_⟩
  intro S hS
  rw [Measure.restrict_apply hS, hid _ (hS.inter hB), ← lintegral_indicator hB]
  refine lintegral_congr fun x => ?_
  by_cases h : x ∈ B
  · rw [Set.indicator_of_mem h]
    congr 1
    ext t
    simp [hfix, h]
  · have he : update x i ⁻¹' (S ∩ B) = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => h ((hfix x t).mp ht.2)
    rw [Set.indicator_of_notMem h, he, measure_empty]

lemma lowerTail_one_finite {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    [IsFiniteMeasure ν] {s : ℝ} (hs : 0 ≤ s) :
    LowerTail ν (fun _ => 1) s (ν.real Set.univ) := by
  intro r hr
  by_cases h : 1 ≤ r
  · simp only [h, Set.ofPred_true, powerLaw, Measure.real]
    exact (ENNReal.ofReal_toReal (measure_ne_top ν Set.univ)).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right ENNReal.toReal_nonneg
        (Real.one_le_rpow h hs)))
  · simp [h]

end Mbl.Probability
