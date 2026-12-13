module

public import Mbl.TraceBasis.Integration

/-!
# A finite matrix field

A layer of a block decomposition consists of a fixed finite number
of coordinates, a measurable parameter and a measurement on those
coordinates. Each basis can depend on the parameter. We measure
the error and squared distance using the average over the coordinates
and over the parameter.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory MeasureTheory
open scoped ComplexOrder MatrixOrder

/-- One layer of a block decomposition, with no independence or
regularity requirement on the measurable parameter. -/
structure Layer where
  K : Type
  [finite : Fintype K]
  [decide : DecidableEq K]
  [inhabited : Nonempty K]
  I : Type
  [countable : Countable I]
  [outcome : Nonempty I]
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  [finiteMeasure : IsFiniteMeasure μ]
  A : Ω → I → Matrix K K ℂ
  valid : ∀ x, Measurement (A x)
  measurable : ∀ i, Measurable fun x => A x i

attribute [instance] Layer.finite Layer.decide Layer.inhabited Layer.countable Layer.outcome
    Layer.space Layer.finiteMeasure

/-- A measurable field of unitary matrices on one layer. -/
structure Field (S : Layer) where
  matrix : S.Ω → Matrix S.K S.K ℂ
  measurable : Measurable matrix
  unitary : ∀ x, matrix x ∈ _root_.unitary (Matrix S.K S.K ℂ)

/-- Average defect of the measurement. -/
def Layer.defect (S : Layer) : ℝ := ∫ x, loss (S.A x) (S.A x) ∂S.μ

namespace Field

variable {S : Layer}

/-- Average optimal label error. -/
def error (U : Field S) : ℝ := ∫ x, basisError (S.A x) (U.matrix x) ∂S.μ

/-- Squared distance in the normalized trace. -/
def square (U V : Field S) : ℝ := ∫ x, hsSq (U.matrix x - V.matrix x) ∂S.μ

def identity (S : Layer) : Field S :=
  ⟨fun _ => 1, measurable_const, fun _ => one_mem _⟩

lemma square_nonneg (U V : Field S) : 0 ≤ square U V :=
  integral_nonneg fun _ => hsSq_nonneg _

lemma error_nonneg (U : Field S) : 0 ≤ error U :=
  integral_nonneg fun x => ((S.valid x).basisError_bounds (U.unitary x)).1

lemma defect_le (U : Field S) : S.defect ≤ 2 * error U :=
  integrated_defect_le_error S.valid S.measurable U.measurable U.unitary

lemma change (U V : Field S) : error U ≤ 2 * (error V + square U V) :=
  integrated_change S.valid S.measurable U.measurable U.unitary V.measurable V.unitary

theorem update (U : Field S) {e : ℝ} (h : U.error ≤ 2 * e) :
    ∃ V : Field S, V.error ≤ 2 * S.defect ∧ square V U ≤ 16 * e + 8 * S.defect := by
  obtain ⟨V, hm, hu, he, hd⟩ := integrated_update S.valid S.measurable U.measurable U.unitary
    (μ := S.μ) h (e₂ := S.defect) le_rfl
  exact ⟨⟨V, hm, hu⟩, he, hd⟩

theorem initial (S : Layer) : ∃ U : Field S, U.error ≤ 2 * S.defect := by
  obtain ⟨U, he, _⟩ := (identity S).update (e := (identity S).error)
    (by linarith [(identity S).error_nonneg])
  exact ⟨U, he⟩

end Field

lemma Layer.defect_nonneg (S : Layer) : 0 ≤ S.defect :=
  integral_nonneg fun x => (S.valid x).defect_bounds.1

end Mbl.TraceBasis
