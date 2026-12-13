module

public import Mbl.TraceBasis.Update

/-!
# Loss with optimal labels

For each column the largest of the probabilities of a measurement
is attained, even with infinitely many outcomes. Optimizing this
way on both the old and the new columns removes the labels from the
bounds on the basis update.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory
open scoped ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K]
    {A : I → Matrix K K ℂ} {U W : Matrix K K ℂ}

/-- The error on one column, with the most likely outcome as its label. -/
def columnError (A : I → Matrix K K ℂ) (U : Matrix K K ℂ) (j : K) : ℝ :=
  1 - ⨆ i, (coords U (A i) j j).re

/-- Uniform mean of the optimal error probabilities. -/
def basisError (A : I → Matrix K K ℂ) (U : Matrix K K ℂ) : ℝ :=
  (∑ j, columnError A U j) / (Fintype.card K : ℝ)

namespace Measurement

variable (h : Measurement A) (hu : U ∈ unitary (Matrix K K ℂ))

include h hu in
theorem column_total (j : K) : HasSum (fun i => (coords U (A i) j j).re) 1 := by
  have ht := (h.total.mul_left (star U)).mul_right U
  rw [mul_one, (Unitary.mem_iff.mp hu).1] at ht
  simpa only [coords, Matrix.diag_apply, Matrix.one_apply_eq, Complex.one_re] using
    Complex.hasSum_re (Pi.hasSum.mp ht.matrix_diag j)

include h hu in
theorem optimal_outcome (j : K) :
    ∃ i, columnError A U j = 1 - (coords U (A i) j j).re := by
  have ht := h.column_total hu j
  obtain ⟨i, _, hi⟩ := largest_outside (fun i => (h.column_bounds hu i j).1) ht.summable
    ∅ (by rw [sum_empty, ht.tsum_eq]; exact zero_lt_one)
  have hg : IsGreatest (Set.range (fun k => (coords U (A k) j j).re))
      (coords U (A i) j j).re := by
    refine ⟨⟨i, rfl⟩, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hi k (notMem_empty _)
  exact ⟨i, congrArg (1 - ·) hg.csSup_eq⟩

include h hu in
lemma columnError_bounds (j : K) :
    0 ≤ columnError A U j ∧ columnError A U j ≤ 1 := by
  obtain ⟨i, hi⟩ := h.optimal_outcome hu j
  rw [hi]
  exact ⟨sub_nonneg.mpr (h.column_bounds hu _ _).2,
    sub_le_self _ (h.column_bounds hu _ _).1⟩

include h hu in
lemma columnError_le (i : I) (j : K) :
    columnError A U j ≤ 1 - (coords U (A i) j j).re := by
  refine sub_le_sub_left (le_ciSup ?_ i) 1
  exact ⟨1, Set.forall_mem_range.mpr (fun k => (h.column_bounds hu k j).2)⟩

include h hu in
lemma basisError_bounds [Nonempty K] : 0 ≤ basisError A U ∧ basisError A U ≤ 1 := by
  unfold basisError
  refine ⟨div_nonneg (sum_nonneg fun j _ => (h.columnError_bounds hu j).1) (by positivity),
    (div_le_iff₀ (by positivity)).mpr ?_⟩
  simpa using sum_le_sum (s := univ) (fun j _ => (h.columnError_bounds hu j).2)

include h in
lemma defect_bounds [Nonempty K] : 0 ≤ loss A A ∧ loss A A ≤ 1 := by
  rw [h.loss_self]
  have hle := h.total_sq.tsum_le_tsum
    (fun p => by nlinarith [h.weight_nonneg p, h.weight_le_one p]) h.total_weight.summable
  rw [h.total_weight.tsum_eq] at hle
  refine ⟨div_nonneg (sub_nonneg.mpr hle) (by positivity), (div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul]
  exact sub_le_self _ (tsum_nonneg (fun _ => sq_nonneg _))

section Labels

variable [DecidableEq I]

include h hu in
theorem basisError_le (l : K → I) : basisError A U ≤ loss A (partition U l) := by
  rw [basisError, loss_partition _ hu]
  exact div_le_div_of_nonneg_right (sum_le_sum fun j _ => h.columnError_le hu _ _) (by positivity)

include h hu in
theorem optimal_labels : ∃ l : K → I, basisError A U = loss A (partition U l) := by
  choose l hl using h.optimal_outcome hu
  refine ⟨l, ?_⟩
  rw [basisError, loss_partition _ hu]
  simp_rw [hl]

end Labels

include h in
/-- No prescribed labeling is needed for the update. -/
theorem update_optimal (hw : W ∈ unitary (Matrix K K ℂ)) :
    ∃ U : Matrix K K ℂ, U ∈ unitary (Matrix K K ℂ) ∧
      basisError A U ≤ 2 * loss A A ∧
      hsSq (U - W) ≤ 8 * (basisError A W + loss A A) := by
  classical
  obtain ⟨l, hl⟩ := h.optimal_labels hw
  obtain ⟨U, m, hu, he, hd⟩ := h.update hw l
  exact ⟨U, hu, (h.basisError_le hu m).trans he, hl.symm ▸ hd⟩

end Measurement

end Mbl.TraceBasis
