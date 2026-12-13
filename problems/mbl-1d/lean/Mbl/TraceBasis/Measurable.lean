module

public import Mbl.TraceBasis.Errors
public import Mbl.TraceBasis.Selector
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Measurable bases for random measurements

The environment can be an arbitrary measurable space. For a countable
outcome set, the optimal errors are measurable as soon as the matrix
entries are. Compactness of the unitary group and the measurable
selection theorem then give a basis depending measurably on the
environment, with the pointwise rounding and distance bounds.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory MeasureTheory
open scoped ComplexOrder MatrixOrder

variable {K I Ω : Type*} [Fintype K] [DecidableEq K] [MeasurableSpace Ω]
    {A : Ω → I → Matrix K K ℂ} {U W : Ω → Matrix K K ℂ}

omit [DecidableEq K] in
theorem continuous_hsSq : Continuous (hsSq (ι := K)) :=
  (Complex.continuous_re.comp (continuous_id.star.mul continuous_id).matrix_trace).div_const _

omit [DecidableEq K] in
theorem continuous_column {T : Type*} [TopologicalSpace T]
    {V B : T → Matrix K K ℂ} (hv : Continuous V) (hb : Continuous B) (j : K) :
    Continuous (fun x => (coords (V x) (B x) j j).re) :=
  Complex.continuous_re.comp (((hv.star.mul hb).mul hv).matrix_elem j j)

omit [DecidableEq K] in
theorem measurable_column {V B : Ω → Matrix K K ℂ}
    (hv : Measurable V) (hb : Measurable B) (j : K) :
    Measurable (fun x => (coords (V x) (B x) j j).re) := by
  apply Complex.continuous_re.measurable.comp
  simp only [coords, Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply]
  refine measurable_fun_sum _ fun r _ => Measurable.mul
    (measurable_fun_sum _ fun i _ => ?_) hv.eval_matrix
  exact (continuous_star.measurable.comp hv.eval_matrix).mul hb.eval_matrix

open scoped Matrix.Norms.L2Operator in
lemma compact_unitary [Nonempty K] : CompactSpace (unitary (Matrix K K ℂ)) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : Matrix K K ℂ) 1).of_isClosed_subset isClosed_unitary ?_
  intro V hv
  rw [Metric.mem_closedBall, dist_zero_right, CStarRing.norm_of_mem_unitary hv]

variable [Countable I]

omit [DecidableEq K] in
theorem measurable_basisError (ha : ∀ i, Measurable fun x => A x i) (hu : Measurable U) :
    Measurable (fun x => basisError (A x) (U x)) := by
  unfold basisError columnError
  refine Measurable.div_const (measurable_fun_sum _ fun j _ =>
    measurable_const.sub (Measurable.iSup fun i => ?_)) _
  exact measurable_column hu (ha i) j

theorem measurable_defect (ha : ∀ i, Measurable fun x => A x i) :
    Measurable (fun x => loss (A x) (A x)) := by
  have hc : Continuous (fun V : Matrix K K ℂ => (trace ((1 - V) * V)).re) :=
    Complex.continuous_re.comp
      (((continuous_const.sub continuous_id).mul continuous_id).matrix_trace)
  exact (Measurable.tsum fun i => hc.measurable.comp (ha i)).div_const _

section Labels

variable [DecidableEq I]

omit [Countable I] in
theorem continuous_labeled (B : I → Matrix K K ℂ) (l : K → I) :
    Continuous (fun V : unitary (Matrix K K ℂ) => loss B (partition V.val l)) := by
  rw [show (fun V : unitary (Matrix K K ℂ) => loss B (partition V.val l)) =
    (fun V : unitary (Matrix K K ℂ) =>
      (∑ j, (1 - (coords V.val (B (l j)) j j).re)) / (Fintype.card K : ℝ)) from
      funext fun V => loss_partition _ V.prop _]
  refine Continuous.div_const (continuous_finsetSum _ fun j _ => continuous_const.sub ?_) _
  exact continuous_column continuous_subtype_val continuous_const j

omit [Countable I] in
theorem measurable_labeled (ha : ∀ i, Measurable fun x => A x i)
    (V : unitary (Matrix K K ℂ)) (l : K → I) :
    Measurable (fun x => loss (A x) (partition V.val l)) := by
  rw [show (fun x => loss (A x) (partition V.val l)) =
    (fun x => (∑ j, (1 - (coords V.val (A x (l j)) j j).re)) / (Fintype.card K : ℝ)) from
      funext fun x => loss_partition (A x) V.prop l]
  refine Measurable.div_const (measurable_fun_sum _ fun j _ => measurable_const.sub ?_) _
  exact measurable_column measurable_const (ha _) j

end Labels

variable [Nonempty K] [Nonempty I]

open scoped Matrix.Norms.L2Operator in
set_option maxHeartbeats 600000 in
/-- For every realization of a random measurement, round to a basis
whose loss and distance from a prescribed old basis are controlled.
Both the matrix and the new labels are measurable. -/
theorem measurable_update_labeled [DecidableEq I] [MeasurableSpace I]
    (h : ∀ x, Measurement (A x)) (ha : ∀ i, Measurable fun x => A x i)
    (hw : Measurable W) (hu : ∀ x, W x ∈ unitary (Matrix K K ℂ)) :
    ∃ (U : Ω → Matrix K K ℂ) (l : Ω → K → I), Measurable U ∧ Measurable l ∧
      ∀ x, U x ∈ unitary (Matrix K K ℂ) ∧
        loss (A x) (partition (U x) (l x)) ≤ 2 * loss (A x) (A x) ∧
        hsSq (U x - W x) ≤ 8 * (basisError (A x) (W x) + loss (A x) (A x)) := by
  classical
  let : CompactSpace (unitary (Matrix K K ℂ)) := compact_unitary
  let g (x : Ω) (l : K → I) (V : unitary (Matrix K K ℂ)) :=
    max (loss (A x) (partition V.val l) - 2 * loss (A x) (A x))
      (hsSq (V.val - W x) - 8 * (basisError (A x) (W x) + loss (A x) (A x)))
  have hc (x : Ω) (l : K → I) : Continuous (g x l) :=
    ((continuous_labeled (A x) l).sub continuous_const).max
      ((continuous_hsSq.comp (continuous_subtype_val.sub continuous_const)).sub continuous_const)
  have hm (l : K → I) (V : unitary (Matrix K K ℂ)) : Measurable fun x => g x l V :=
    ((measurable_labeled ha V l).sub (measurable_const.mul (measurable_defect ha))).max
      ((continuous_hsSq.measurable.comp (measurable_const.sub hw)).sub
        (measurable_const.mul ((measurable_basisError ha hw).add (measurable_defect ha))))
  have he (x : Ω) : ∃ l V, g x l V ≤ 0 := by
    obtain ⟨l, hl⟩ := (h x).optimal_labels (hu x)
    obtain ⟨V, m, hv, he, hd⟩ := (h x).update (hu x) l
    exact ⟨m, ⟨V, hv⟩, max_le (sub_nonpos.mpr he) (sub_nonpos.mpr (hl.symm ▸ hd))⟩
  obtain ⟨l, V, hl, hv, hb⟩ := Selector.countable_compact hc hm he
  refine ⟨fun x => (V x).val, l, measurable_subtype_coe.comp hv, hl, fun x => ⟨(V x).prop, ?_⟩⟩
  simpa only [g, max_le_iff, sub_nonpos, Function.comp_apply] using hb x

/-- The measurable basis update with the loss evaluated using optimal
labels. No choice of measurable labels at the earlier scale is needed. -/
theorem measurable_update (h : ∀ x, Measurement (A x))
    (ha : ∀ i, Measurable fun x => A x i)
    (hw : Measurable W) (hu : ∀ x, W x ∈ unitary (Matrix K K ℂ)) :
    ∃ U : Ω → Matrix K K ℂ, Measurable U ∧ ∀ x, U x ∈ unitary (Matrix K K ℂ) ∧
      basisError (A x) (U x) ≤ 2 * loss (A x) (A x) ∧
      hsSq (U x - W x) ≤ 8 * (basisError (A x) (W x) + loss (A x) (A x)) := by
  classical
  let : MeasurableSpace I := ⊤
  obtain ⟨U, l, hm, _, hb⟩ := measurable_update_labeled h ha hw hu
  exact ⟨U, hm, fun x => ⟨(hb x).1,
    ((h x).basisError_le (hb x).1 (l x)).trans (hb x).2.1, (hb x).2.2⟩⟩

end Mbl.TraceBasis
