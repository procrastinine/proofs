module

public import Mbl.TraceBasis.Measurable
public import Mbl.TraceBasis.Stability

/-!
# Averaged distance between successive measurable bases

For arbitrary finite measures, the normalized error and trace
defect are bounded by one and the update has integrable squared
distance. Averaging the pointwise alignment inequality gives
the constants used in the simultaneous approximation theorem.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory MeasureTheory

variable {K I Ω : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    [Countable I] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Ω → I → Matrix K K ℂ} {W : Ω → Matrix K K ℂ}

lemma integrable_basisError (h : ∀ x, Measurement (A x))
    (ha : ∀ i, Measurable fun x => A x i)
    (hw : Measurable W) (hu : ∀ x, W x ∈ unitary (Matrix K K ℂ)) :
    Integrable (fun x => basisError (A x) (W x)) μ := by
  refine Integrable.of_bound (measurable_basisError ha hw).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg ((h x).basisError_bounds (hu x)).1]
  exact ((h x).basisError_bounds (hu x)).2

lemma integrable_defect (h : ∀ x, Measurement (A x))
    (ha : ∀ i, Measurable fun x => A x i) :
    Integrable (fun x => loss (A x) (A x)) μ := by
  refine Integrable.of_bound (measurable_defect ha).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (h x).defect_bounds.1]
  exact (h x).defect_bounds.2

omit [Countable I] in
lemma integrable_distance {U : Ω → Matrix K K ℂ}
    (hU : Measurable U) (hu : ∀ x, U x ∈ unitary (Matrix K K ℂ))
    (hW : Measurable W) (hw : ∀ x, W x ∈ unitary (Matrix K K ℂ)) :
    Integrable (fun x => hsSq (U x - W x)) μ := by
  refine Integrable.of_bound (continuous_hsSq.measurable.comp
    (Measurable.of_eval_matrix (fun x => U x - W x) fun _ _ =>
      hU.eval_matrix.sub hW.eval_matrix)).aestronglyMeasurable 4
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (hsSq_nonneg _)]
  refine (hsSq_sub_le (U x) (W x)).trans ?_
  rw [hsSq, hsSq, (Unitary.mem_iff.mp (hu x)).1, (Unitary.mem_iff.mp (hw x)).1,
    trace_one, Complex.natCast_re, div_self (by positivity)]
  norm_num

/-- The trace defect bounds the error of the best labeling from below. -/
theorem integrated_defect_le_error (h : ∀ x, Measurement (A x))
    (ha : ∀ i, Measurable fun x => A x i)
    (hw : Measurable W) (hu : ∀ x, W x ∈ unitary (Matrix K K ℂ)) :
    (∫ x, loss (A x) (A x) ∂μ) ≤ 2 * (∫ x, basisError (A x) (W x) ∂μ) := by
  rw [← integral_const_mul]
  exact integral_mono (integrable_defect h ha) ((integrable_basisError h ha hw hu).const_mul 2)
    (fun x => (h x).defect_le_error (hu x))

/-- The normalized square distance controls the cost of passing
between any two measurable bases. -/
theorem integrated_change {U : Ω → Matrix K K ℂ} (h : ∀ x, Measurement (A x))
    (ha : ∀ i, Measurable fun x => A x i)
    (hU : Measurable U) (hu : ∀ x, U x ∈ unitary (Matrix K K ℂ))
    (hW : Measurable W) (hw : ∀ x, W x ∈ unitary (Matrix K K ℂ)) :
    (∫ x, basisError (A x) (U x) ∂μ) ≤ 2 * ((∫ x, basisError (A x) (W x) ∂μ) +
      (∫ x, hsSq (U x - W x) ∂μ)) := by
  have ho := integrable_basisError (μ := μ) h ha hW hw
  have hd := integrable_distance (μ := μ) hU hu hW hw
  rw [← integral_add ho hd, ← integral_const_mul]
  exact integral_mono (integrable_basisError h ha hU hu) ((ho.add hd).const_mul 2)
    (fun x => (h x).change_basis (hu x) (hw x))

variable [Nonempty I]

/-- The normalized squared distance cost of a measurable update,
integrated without any restriction on the ambient measurable space. -/
theorem integrated_update (h : ∀ x, Measurement (A x))
    (ha : ∀ i, Measurable fun x => A x i)
    (hw : Measurable W) (hu : ∀ x, W x ∈ unitary (Matrix K K ℂ))
    {e₁ e₂ : ℝ} (h₁ : (∫ x, basisError (A x) (W x) ∂μ) ≤ 2 * e₁)
    (h₂ : (∫ x, loss (A x) (A x) ∂μ) ≤ e₂) :
    ∃ U : Ω → Matrix K K ℂ, Measurable U ∧ (∀ x, U x ∈ unitary (Matrix K K ℂ)) ∧
      (∫ x, basisError (A x) (U x) ∂μ) ≤ 2 * e₂ ∧
      (∫ x, hsSq (U x - W x) ∂μ) ≤ 16 * e₁ + 8 * e₂ := by
  obtain ⟨U, hm, hb⟩ := measurable_update h ha hw hu
  have hv (x : Ω) := (hb x).1
  have ho := integrable_basisError (μ := μ) h ha hw hu
  have hd := integrable_defect (μ := μ) h ha
  refine ⟨U, hm, hv, ?_, ?_⟩
  · have he := integral_mono (integrable_basisError (μ := μ) h ha hm hv)
      (hd.const_mul 2) (fun x => (hb x).2.1)
    rw [integral_const_mul] at he
    linarith
  · have hi := integrable_distance (μ := μ) hm hv hw hu
    have he := integral_mono hi ((ho.add hd).const_mul 8) (fun x => (hb x).2.2)
    simp only [Pi.add_apply, integral_const_mul, integral_add ho hd] at he
    linarith

end Mbl.TraceBasis
