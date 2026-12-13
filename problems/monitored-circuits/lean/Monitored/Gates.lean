module

public import Monitored.Haar
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-!
# Haar probability for independent gates

The matrix sizes and the number of gates are arbitrary and finite.
For the continuous ensembles it suffices that the joint law have a
density relative to this product measure.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open MeasureTheory Set

namespace Monitored

abbrev Gate (I : Type*) [DecidableEq I] [Fintype I] := ↥(unitary (Matrix I I ℂ))

variable (I : Type*) [DecidableEq I] [Fintype I]

theorem gate_compact : CompactSpace (Gate I) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : Matrix I I ℂ) (‖(1 : Matrix I I ℂ)‖ + 1)).of_isClosed_subset
    isClosed_unitary
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have h : ‖(1 : Matrix I I ℂ)‖ = ‖x‖ * ‖x‖ := by
    rw [← CStarRing.norm_star_mul_self, hx.1]
  nlinarith [sq_nonneg (‖x‖ - 1)]

def gateGroup : TopologicalSpace.PositiveCompacts (Gate I) := by
  haveI := gate_compact I
  exact ⟨⟨univ, isCompact_univ⟩, by simp⟩

def haarGate : Measure (Gate I) := Measure.haarMeasure (gateGroup I)

instance : IsProbabilityMeasure (haarGate I) :=
  ⟨Measure.haarMeasure_self (K₀ := gateGroup I)⟩

instance : (haarGate I).IsMulLeftInvariant := by unfold haarGate; infer_instance

variable {J : Type*} (ι : J → Type*) [∀ j, DecidableEq (ι j)] [∀ j, Fintype (ι j)]

abbrev AlgebraOf := ∀ j, Matrix (ι j) (ι j) ℂ
abbrev Gates := ∀ j, Gate (ι j)

def entries : Gates ι →* AlgebraOf ι where
  toFun g j := (g j).val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem entries_measurable : Measurable (entries ι) :=
  Measurable.of_eval fun j => measurable_subtype_coe.comp
    (measurable_pi_apply (X := fun j => Gate (ι j)) j)

theorem entries_range : range (entries ι) = unitary (AlgebraOf ι) := by
  ext a
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨funext fun j => (g j).property.1, funext fun j => (g j).property.2⟩
  · intro ha
    exact ⟨fun j => ⟨a j, congrFun ha.1 j, congrFun ha.2 j⟩, rfl⟩

variable [Fintype J]

abbrev haarGates := Measure.pi fun j => haarGate (ι j)

theorem gates_ae_ne_zero {f : AlgebraOf ι → ℂ}
    (hf : AnalyticOnNhd ℂ f univ) {y : AlgebraOf ι} (hy : f y ≠ 0) :
    ∀ᵐ g ∂haarGates ι, f (entries ι g) ≠ 0 :=
  UnitaryLaw.haar_ae_ne_zero _ _ (entries_measurable ι) (entries_range ι) hf hy

abbrev WithEncoder := AlgebraOf ι × Matrix I I ℂ

abbrev haarEncoded := (haarGates ι).prod (haarGate I)

def encodedEntries : Gates ι × Gate I →* WithEncoder I ι where
  toFun g := (entries ι g.1, g.2.val)
  map_one' := rfl
  map_mul' _ _ := rfl

omit [Fintype J] in
theorem encodedEntries_measurable : Measurable (encodedEntries I ι) :=
  ((entries_measurable ι).comp measurable_fst).prodMk
    (measurable_subtype_coe.comp measurable_snd)

omit [Fintype J] in
theorem encodedEntries_range : range (encodedEntries I ι) = unitary (WithEncoder I ι) := by
  ext a
  constructor
  · rintro ⟨⟨g, w⟩, rfl⟩
    have h : entries ι g ∈ unitary (AlgebraOf ι) :=
      show entries ι g ∈ (unitary (AlgebraOf ι) : Set _) from entries_range ι ▸ mem_range_self g
    exact ⟨Prod.ext h.1 w.property.1, Prod.ext h.2 w.property.2⟩
  · intro ha
    have h : a.1 ∈ unitary (AlgebraOf ι) :=
      ⟨congrArg Prod.fst ha.1, congrArg Prod.fst ha.2⟩
    obtain ⟨g, hg⟩ := show a.1 ∈ range (entries ι) from (entries_range ι).symm ▸ h
    exact ⟨(g, ⟨a.2, congrArg Prod.snd ha.1, congrArg Prod.snd ha.2⟩), Prod.ext hg rfl⟩

theorem encoded_ae_ne_zero {f : WithEncoder I ι → ℂ}
    (hf : AnalyticOnNhd ℂ f univ) {y : WithEncoder I ι} (hy : f y ≠ 0) :
    ∀ᵐ g ∂haarEncoded I ι, f (encodedEntries I ι g) ≠ 0 := by
  have : (haarEncoded I ι).IsMulLeftInvariant :=
    Measure.prod.instIsMulLeftInvariant (μ := haarGates ι) (ν := haarGate I)
  exact UnitaryLaw.haar_ae_ne_zero _ _ (encodedEntries_measurable I ι)
    (encodedEntries_range I ι) hf hy

end Monitored
