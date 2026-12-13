module

public import Mbl.TraceBasis.Field
public import Mbl.TraceBasis.Blocks
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Refinement of a layer

A uniformly chosen subblock of a random large block has the law
of the smaller layer. Its compressed measurement may be relabeled.
These hypotheses imply, by finite-dimensional compression and
integration, all three facts needed for iteration. The defect
decreases, while distances and optimal errors of old bases are
unchanged.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory MeasureTheory
open scoped ComplexOrder MatrixOrder
open scoped ENNReal

/-- The uniform law on a finite index set. -/
def uniform (B : Type) [Fintype B] [MeasurableSpace B] : Measure B :=
  (Fintype.card B : ℝ≥0∞)⁻¹ • Measure.count

instance uniform_finite {B : Type} [Fintype B] [MeasurableSpace B] [Nonempty B] :
    IsFiniteMeasure (uniform B) := by
  refine ⟨?_⟩
  rw [uniform, smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (by positivity)) (measure_lt_top _ _)

lemma integral_uniform {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (f : B → ℝ) : (∫ b, f b ∂uniform B) = (∑ b, f b) / (Fintype.card B : ℝ) := by
  rw [uniform, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, div_eq_inv_mul]

/-- Splitting a large block into small blocks by a finite label.
The change of parameters need not be injective. -/
structure Refinement (S T : Layer) where
  B : Type
  [finite : Fintype B]
  [decide : DecidableEq B]
  [inhabited : Nonempty B]
  [space : MeasurableSpace B]
  [discrete : MeasurableSingletonClass B]
  split : T.K ≃ S.K × B
  parameter : T.Ω × B → S.Ω
  law : MeasurePreserving parameter (T.μ.prod (uniform B)) S.μ
  compress : ∀ᵐ x ∂T.μ, Compresses split (T.A x) (fun b => S.A (parameter (x,b)))

attribute [instance] Refinement.finite Refinement.decide Refinement.inhabited
  Refinement.space Refinement.discrete

namespace Refinement

variable {S T : Layer} (r : Refinement S T)

/-- Averaging over subblocks transports integrable functions. -/
lemma average {f : S.Ω → ℝ} (hf : Integrable f S.μ) :
    Integrable (fun x => (∑ b, f (r.parameter (x,b))) / (Fintype.card r.B : ℝ)) T.μ ∧
    (∫ x, (∑ b, f (r.parameter (x,b))) / (Fintype.card r.B : ℝ) ∂T.μ) = ∫ y, f y ∂S.μ := by
  have hi := (r.law.integrable_comp hf.aestronglyMeasurable).mpr hf
  have he : (∫ x, (f ∘ r.parameter) x ∂T.μ.prod (uniform r.B)) = ∫ y, f y ∂S.μ := by
    rw [← r.law.map_eq, integral_map r.law.measurable.aemeasurable
      (by rw [r.law.map_eq]; exact hf.aestronglyMeasurable)]
    rfl
  rw [integral_prod _ hi] at he
  simpa only [integral_uniform, Function.comp_apply] using And.intro hi.integral_prod_left he

/-- A basis on small blocks, now viewed in the larger blocks. -/
def lift (U : Field S) : Field T where
  matrix x := enlarge r.split fun b => U.matrix (r.parameter (x,b))
  measurable := measurable_enlarge r.split fun _ =>
    U.measurable.comp (r.law.measurable.comp measurable_prodMk_right)
  unitary _ := enlarge_unitary r.split fun _ => U.unitary _

theorem square (U V : Field S) : (r.lift U).square (r.lift V) = U.square V := by
  have hi := integrable_distance (μ := S.μ) U.measurable U.unitary V.measurable V.unitary
  simpa only [Field.square, lift, hsSq_enlarge_sub] using (r.average hi).2

theorem error (U : Field S) : (r.lift U).error = U.error := by
  have hi := integrable_basisError (μ := S.μ) S.valid S.measurable U.measurable U.unitary
  refine (integral_congr_ae ?_).trans (r.average hi).2
  filter_upwards [r.compress] with x hx
  exact hx.basis_error _

include r in
theorem defect : T.defect ≤ S.defect := by
  obtain ⟨hi, he⟩ := r.average (integrable_defect (μ := S.μ) S.valid S.measurable)
  refine (integral_mono_ae (integrable_defect T.valid T.measurable) hi ?_).trans_eq he
  filter_upwards [r.compress] with x hx
  exact hx.defect (T.valid x) (fun _ => S.valid _)

end Refinement

end Mbl.TraceBasis
