module

public import Mbl.TraceBasis.Matching

/-!
# Aligning two successive bases using a compressed measurement

The same measurement A is compared with two projective partitions.
Positivity of the squared difference between their midpoint and A
bounds their disagreement. In particular a rounded partition can
be realized by a unitary near the old basis, at a cost controlled by
its original error on A and the trace defect of A.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory
open scoped ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K]
    {A Q R : I → Matrix K K ℂ} {U W : Matrix K K ℂ}

lemma trace_total (h : Measurement A) :
    HasSum (fun i => (trace (A i)).re) (Fintype.card K : ℝ) := by
  simpa only [trace_one, Complex.natCast_re] using Complex.hasSum_re h.total.matrix_trace

lemma Projective.summable_error (hq : Projective Q) (B : I → Matrix K K ℂ) :
    Summable (fun i => (trace ((1 - B i) * Q i)).re) := by
  classical
  obtain ⟨V, m, _, rfl⟩ := hq.realize
  apply summable_of_ne_finset_zero (s := univ.image m)
  intro i hi
  rw [trace_partition]
  refine sum_eq_zero fun j _ => ite_eq_right ?_
  exact fun h => hi (mem_image.mpr ⟨j, mem_univ _, h⟩)

/-- Positivity of the square at one outcome. Extra linear trace
terms cancel on summation over the complete measurements. -/
lemma midpoint_bound {A Q R : Matrix K K ℂ}
    (ha : A.IsHermitian) (hq : Q.IsHermitian) (hr : R.IsHermitian)
    (hq' : Q * Q = Q) (hr' : R * R = R) :
    0 ≤ 4 * (trace ((1 - A) * R)).re + 4 * (trace ((1 - A) * Q)).re -
      4 * (trace ((1 - A) * A)).re - 2 * (trace ((1 - Q) * R)).re +
      4 * (trace A).re - 3 * (trace Q).re - (trace R).re := by
  let Y := Q + R - (A + A)
  have hy : star Y = Y := by
    unfold Y
    rw [star_sub, star_add, star_add, ha.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq,
      hr.isSelfAdjoint.star_eq]
  have he : 0 ≤ (trace (star Y * Y)).re :=
    (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self Y).trace_nonneg).1
  rw [hy] at he
  simp only [Y, sub_mul, mul_sub, add_mul, mul_add, one_mul, hq', hr',
    trace_add, trace_sub, Complex.add_re, Complex.sub_re] at he ⊢
  rw [Matrix.trace_mul_comm R Q, Matrix.trace_mul_comm R A, Matrix.trace_mul_comm Q A] at he
  linarith

/-- Trace disagreement is controlled by two errors minus the defect.
The cancellation works for arbitrary, even infinite, outcome sets. -/
theorem Measurement.compare (ha : Measurement A) (hq : Projective Q) (hr : Projective R) :
    loss Q R ≤ 2 * (loss A R + loss A Q - loss A A) := by
  have h1 := ((hr.summable_error A).hasSum.mul_left 4).add
    ((hq.summable_error A).hasSum.mul_left 4)
  have h2 := (h1.sub (ha.defect_sum.mul_left 4)).sub
    ((hr.summable_error Q).hasSum.mul_left 2)
  have h3 := ((h2.add ((trace_total ha).mul_left 4)).sub
    ((trace_total hq.toMeasurement).mul_left 3)).sub (trace_total hr.toMeasurement)
  have h := h3.nonneg fun i => midpoint_bound (ha.positive i).isHermitian
    (hq.positive i).isHermitian (hr.positive i).isHermitian (hq.idempotent i) (hr.idempotent i)
  rw [ha.loss_self, loss, loss, loss, ← add_div, ← sub_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

variable [DecidableEq I]

/-- Realize a prescribed new partition, changing the basis by a cost
controlled by its loss and the old loss against the same measurement. -/
theorem Measurement.align (ha : Measurement A) (hq : Projective Q)
    (hw : W ∈ unitary (Matrix K K ℂ)) (l : K → I) :
    ∃ (U : Matrix K K ℂ) (m : K → I), U ∈ unitary (Matrix K K ℂ) ∧ partition U m = Q ∧
      hsSq (U - W) ≤ 8 * (loss A (partition W l) + loss A Q - loss A A) := by
  obtain ⟨U, m, hu, he, _, hb⟩ := hq.matchBasis hw l
  exact ⟨U, m, hu, he, by linarith [ha.compare hq (partition_projective hw l)]⟩

/-- One simultaneous rounding and alignment step. The updated basis
has loss at most twice the defect, and its mean squared change is
at most eight times the sum of the old loss and the defect. -/
theorem Measurement.update (ha : Measurement A)
    (hw : W ∈ unitary (Matrix K K ℂ)) (l : K → I) :
    ∃ (U : Matrix K K ℂ) (m : K → I), U ∈ unitary (Matrix K K ℂ) ∧
      loss A (partition U m) ≤ 2 * loss A A ∧
      hsSq (U - W) ≤ 8 * (loss A (partition W l) + loss A A) := by
  obtain ⟨V, k, _, hq, hr⟩ := ha.round
  obtain ⟨U, m, hu, he, hb⟩ := ha.align hq hw l
  exact ⟨U, m, hu, by rw [he]; exact hr, by linarith⟩

end Mbl.TraceBasis
