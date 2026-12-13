module

public import Mbl.Jacobi.Frame

/-!
# One-coordinate probability bounds for occupation energies

After the other fields have been fixed, the determinant response
controls all admissible eigenframes on the section at once. To integrate
the section bound, project a closed set of finite-dimensional witnesses.
The result is measurable even if no eigenframe has been selected.
-/

@[expose] public section
noncomputable section

open Matrix Finset Function MeasureTheory
open scoped ENNReal

namespace Mbl.Jacobi.Frame

open Probability

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A V : Matrix I I ℝ} {c δ η : ℝ} {F G : FrameData I J → ℝ}

/-- A small value with a large directional response, as witnessed by an
orthonormal family and a compatible first variation. -/
def Event (A V : Matrix I I ℝ) (F G : FrameData I J → ℝ) (c δ η : ℝ) (x : I → ℝ) : Prop :=
  ∃ z, Frame A V x z ∧ |F z - c| ≤ δ ∧ η ≤ |G z|

private lemma closed_forall {X K : Type*} [TopologicalSpace X] {P : X → K → Prop}
    (h : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

theorem measurableSet_event (A V : Matrix I I ℝ) (hF : Continuous F) (hG : Continuous G)
    (c δ η : ℝ) : MeasurableSet {x | Event A V F G c δ η x} := by
  let E : Set ((I → ℝ) × FrameData I J) :=
    {p | Frame A V p.1 p.2 ∧ |F p.2 - c| ≤ δ ∧ η ≤ |G p.2|}
  have hm : IsClosed E := by
    refine IsClosed.and ?_ ((isClosed_le ?_ continuous_const).and
      (isClosed_le continuous_const ?_))
    · refine IsClosed.and (closed_forall fun a => closed_forall fun b => isClosed_eq ?_ ?_)
        (IsClosed.and (closed_forall fun a => closed_forall fun b => isClosed_eq ?_ ?_)
        (IsClosed.and (closed_forall fun a => isClosed_eq ?_ ?_)
          (closed_forall fun a => isClosed_eq ?_ ?_)))
      all_goals fun_prop
    · exact ((hF.comp continuous_snd).sub continuous_const).abs
    · exact (hG.comp continuous_snd).abs
  have he : {x | Event A V F G c δ η x} = Prod.fst '' E := by
    ext x
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨⟨x,z⟩, hz, rfl⟩
    · rintro ⟨⟨_,z⟩, hz, rfl⟩
      exact ⟨z, hz⟩
  have hs := IsSigmaCompact.image continuous_fst
    (isSigmaCompact_univ.of_isClosed_subset hm (Set.subset_univ E))
  obtain ⟨K, hK, hu⟩ := hs
  rw [he, ← hu]
  exact MeasurableSet.iUnion fun m => (hK m).measurableSet

variable {μ : Measure (I → ℝ)} [IsProbabilityMeasure μ]
    {q : ℝ → ℝ≥0∞} {j : I} {d : J → ℝ} {L : ℕ}

/-- Concentration for an energy sum with a substantial diagonal response.
All shifts and weights can be arbitrary real numbers. -/
theorem energy_measure (hA : A.IsHermitian) (hV : V.IsHermitian)
    (hμ : ConditionalBound μ j q) (hd : OccupationSum d L) (c : ℝ)
    (hδ : 0 < δ) (hη : 0 < η) :
    μ {x | Event A V (energy d) (mass d j) c δ η x} ≤
      2 * OccupationSum.rankBound (Fintype.card I) L * q (8 * δ / η) := by
  apply hμ.section_bound (measurableSet_event A V (by unfold energy; fun_prop)
    (by unfold mass; fun_prop) c δ η)
  intro x ν hν
  let E := update x j ⁻¹' {y | Event A V (energy d) (mass d j) c δ η y}
  have h (t : E) : Event A V (energy d) (mass d j) c δ η (update x j t.val) := t.property
  unfold Event at h
  choose z hz using h
  have hr := test hd hA hV x j (fun t : E => t.val) z (fun t => (hz t).1)
  refine (measure_mono ?_).trans (hr.value_measure hν c hδ hη)
  intro t ht
  exact ⟨⟨t, ht⟩, (hz ⟨t, ht⟩).2, rfl⟩

/-- The same bound for a rate in an arbitrary symmetric direction,
with a mixed response test. -/
theorem rate_measure (hA : A.IsHermitian) (hV : V.IsHermitian)
    (hμ : ConditionalBound μ j q) (hd : OccupationSum d L) (c : ℝ)
    (hδ : 0 < δ) (hη : 0 < η) :
    μ {x | Event A V (rate d) (mixed d j) c δ η x} ≤
      4 * (OccupationSum.rankBound (Fintype.card I) L : ℝ≥0∞) ^ 2 * q (8 * δ / η) := by
  apply hμ.section_bound (measurableSet_event A V (by unfold rate; fun_prop)
    (by unfold mixed; fun_prop) c δ η)
  intro x ν hν
  let E := update x j ⁻¹' {y | Event A V (rate d) (mixed d j) c δ η y}
  have h (t : E) : Event A V (rate d) (mixed d j) c δ η (update x j t.val) := t.property
  unfold Event at h
  choose z hz using h
  have hr := test hd hA hV x j (fun t : E => t.val) z (fun t => (hz t).1)
  refine (measure_mono ?_).trans (hr.derivative_measure hν c hδ hη)
  intro t ht
  exact ⟨⟨t, ht⟩, (hz ⟨t, ht⟩).2, rfl⟩

end Mbl.Jacobi.Frame
