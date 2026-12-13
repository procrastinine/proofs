module

public import Mbl.TraceBasis.FlowLift
public import Mbl.TraceBasis.FlowChange

/-!
# Coordinate measurements in random finite layers

We average the transition mass over the layer's parameter. This
quantity compares the error and defect with explicit bounds, and
obeys an exact recursion when one more coordinate is observed.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory MeasureTheory
open scoped ComplexOrder MatrixOrder

variable {S T : Layer} {H : Type*} [DecidableEq H]

namespace Field

/-- Mean transition mass for a coordinate observation. -/
def transition (U : Field S) (q : S.K → H) : ℝ :=
  ∫ x, flow (S.A x) (U.matrix x) q ∂S.μ

lemma measurable_flow (U : Field S) (q : S.K → H) :
    Measurable (fun x => flow (S.A x) (U.matrix x) q) := by
  unfold flow
  refine Measurable.tsum fun i => continuous_hsSq.measurable.comp
    (Measurable.of_eval_matrix _ fun j k => ?_)
  simp only [off, Matrix.of_apply]
  by_cases h : q j = q k
  · simp only [h, ite_true]
    exact measurable_const
  simp only [h, ite_false, coords, Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply]
  refine measurable_fun_sum _ fun r _ => Measurable.mul
    (measurable_fun_sum _ fun m _ => ?_) U.measurable.eval_matrix
  exact (continuous_star.measurable.comp U.measurable.eval_matrix).mul
    (S.measurable i).eval_matrix

lemma integrable_flow (U : Field S) (q : S.K → H) :
    Integrable (fun x => flow (S.A x) (U.matrix x) q) S.μ := by
  refine Integrable.of_bound (U.measurable_flow q).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (flow_nonneg _ _ _)]
  exact ((S.valid x).flow_le (U.unitary x) q).trans
    (sub_le_self _ (S.valid x).defect_bounds.1)

theorem transition_nonneg (U : Field S) (q : S.K → H) : 0 ≤ U.transition q :=
  integral_nonneg fun _ => flow_nonneg _ _ _

theorem transition_error (U : Field S) (q : S.K → H) :
    U.transition q + S.defect ≤ 2 * U.error := by
  have hd := integrable_defect (μ := S.μ) S.valid S.measurable
  have he := integrable_basisError (μ := S.μ) S.valid S.measurable U.measurable U.unitary
  unfold transition Layer.defect error
  rw [← integral_add (U.integrable_flow q) hd, ← integral_const_mul]
  exact integral_mono ((U.integrable_flow q).add hd) (he.const_mul _)
    fun x => (S.valid x).flow_le_error (U.unitary x) q

theorem error_transition (U : Field S) : U.error ≤ U.transition id + S.defect := by
  have hd := integrable_defect (μ := S.μ) S.valid S.measurable
  have he := integrable_basisError (μ := S.μ) S.valid S.measurable U.measurable U.unitary
  unfold transition Layer.defect error
  rw [← integral_add (U.integrable_flow id) hd]
  exact integral_mono he ((U.integrable_flow id).add hd)
    fun x => (S.valid x).error_le_flow (U.unitary x)

theorem transition_change (U V : Field S) (q : S.K → H) :
    U.transition q ≤ 2 * V.transition q + 8 * U.square V := by
  have hd := integrable_distance (μ := S.μ) U.measurable U.unitary V.measurable V.unitary
  unfold transition square
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((V.integrable_flow q).const_mul _) (hd.const_mul _)]
  exact integral_mono (U.integrable_flow q) (((V.integrable_flow q).const_mul _).add
    (hd.const_mul _)) fun x => (S.valid x).flow_change (U.unitary x) (V.unitary x) q

end Field

namespace Refinement

variable (r : Refinement S T)

/-- Reading the same old labels at a finer resolution can only add
nonnegative contributions to the transition mass. -/
theorem transition_mono (U : Field S) (q : S.K → H) :
    U.transition q ≤ (r.lift U).transition (oldLabel r.split q) := by
  obtain ⟨hi, he⟩ := r.average (U.integrable_flow q)
  refine he.ge.trans (integral_mono_ae hi ((r.lift U).integrable_flow _) ?_)
  filter_upwards [r.compress] with x hx
  exact hx.flow_mono (T.valid x) (fun _ => S.valid _) (fun _ => U.unitary _) q

/-- For a joint measurement of the old label and the new coordinate
the increase equals the decrease of the defect. -/
theorem transition_joint (U : Field S) (q : S.K → H) :
    (r.lift U).transition (jointLabel r.split q) + T.defect = U.transition q + S.defect := by
  have hi := integrable_defect (μ := S.μ) S.valid S.measurable
  have hj := integrable_defect (μ := T.μ) T.valid T.measurable
  unfold Field.transition Layer.defect
  rw [← integral_add (U.integrable_flow q) hi,
    ← integral_add ((r.lift U).integrable_flow _) hj]
  refine (integral_congr_ae ?_).trans (r.average ((U.integrable_flow q).add hi)).2
  filter_upwards [r.compress] with x hx
  exact hx.flow_joint (T.valid x) (fun _ => S.valid _) (fun _ => U.unitary _) q

end Refinement

end Mbl.TraceBasis
