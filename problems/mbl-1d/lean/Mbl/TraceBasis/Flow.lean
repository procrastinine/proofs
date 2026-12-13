module

public import Mbl.TraceBasis.Blocks

/-!
# Transition mass between diagonal labels

For a basis and labels on its columns, consider the total squared
mass transferred between unequal labels by the effects of the
measurement. With distinct labels, the sum of that mass and the
defect is the average collision deficit of the column probabilities.
It lies between one and two times the optimal label error.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory MeasureTheory
open scoped ComplexOrder MatrixOrder

variable {K I H : Type*} [Fintype K] [DecidableEq H]

/-- Delete matrix entries within a common label. -/
def off (q : K → H) (X : Matrix K K ℂ) : Matrix K K ℂ :=
  Matrix.of fun j k => if q j = q k then 0 else X j k

/-- Mass transferred between distinct labels by the measurement. -/
def flow (A : I → Matrix K K ℂ) (U : Matrix K K ℂ) (q : K → H) : ℝ :=
  ∑' i, hsSq (off q (coords U (A i)))

omit [Fintype K] in
lemma off_sub (q : K → H) (X Y : Matrix K K ℂ) :
    off q (X - Y) = off q X - off q Y := by
  ext j k
  simp only [off, Matrix.of_apply, Matrix.sub_apply]
  split <;> simp

theorem hsSq_off (q : K → H) (X : Matrix K K ℂ) : hsSq (off q X) ≤ hsSq X := by
  rw [hsSq_eq_sum, hsSq_eq_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => sum_le_sum fun k _ => ?_)
    (Nat.cast_nonneg _)
  simp only [off, Matrix.of_apply]
  split
  · rw [map_zero]
    exact Complex.normSq_nonneg _
  · exact le_rfl

variable [DecidableEq K] {A : I → Matrix K K ℂ} {U : Matrix K K ℂ}

omit [DecidableEq K] in
lemma flow_nonneg (A : I → Matrix K K ℂ) (U : Matrix K K ℂ) (q : K → H) :
    0 ≤ flow A U q := tsum_nonneg fun _ => hsSq_nonneg _

namespace Measurement

variable [Nonempty K] (h : Measurement A) (hu : U ∈ unitary (Matrix K K ℂ))

include h hu in
theorem flow_sum (q : K → H) :
    HasSum (fun i => hsSq (off q (coords U (A i)))) (flow A U q) := by
  apply Summable.hasSum
  exact h.mass.summable.of_nonneg_of_le (fun _ => hsSq_nonneg _) fun i =>
    (hsSq_off _ _).trans_eq (coords_hsSq hu _)

include h hu in
lemma flow_le (q : K → H) : flow A U q ≤ 1 - loss A A :=
  hasSum_le (fun _ => (hsSq_off _ _).trans_eq (coords_hsSq hu _)) (h.flow_sum hu q) h.mass

include h hu in
lemma flow_le_singleton (q : K → H) : flow A U q ≤ flow A U id := by
  refine hasSum_le ?_ (h.flow_sum hu q) (h.flow_sum hu id)
  intro i
  rw [hsSq_eq_sum, hsSq_eq_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => sum_le_sum fun k _ => ?_)
    (Nat.cast_nonneg _)
  by_cases hq : q j = q k
  · simp only [off, Matrix.of_apply, hq, ite_true, map_zero]
    exact Complex.normSq_nonneg _
  · simp [off, hq, show j ≠ k from fun e => hq (congrArg q e)]

omit [Nonempty K] in
include h hu in
lemma collision (j : K) :
    HasSum (fun i => (coords U (A i) j j).re ^ 2)
      (∑' i, (coords U (A i) j j).re ^ 2) :=
  (summable_sq (fun i => (h.column_bounds hu i j).1) (fun i => (h.column_bounds hu i j).2)
    (h.column_total hu j).summable).hasSum

omit [Nonempty K] in
include h hu in
lemma collision_bounds (j : K) :
    columnError A U j ≤ 1 - (∑' i, (coords U (A i) j j).re ^ 2) ∧
      1 - (∑' i, (coords U (A i) j j).re ^ 2) ≤ 2 * columnError A U j := by
  obtain ⟨k, hk⟩ := h.optimal_outcome hu j
  rw [hk]
  constructor
  · have he := (h.column_total hu j).mul_left (coords U (A k) j j).re
    rw [mul_one] at he
    refine sub_le_sub_left (hasSum_le ?_ (h.collision hu j) he) _
    intro i
    have hl := h.columnError_le hu i j
    rw [hk] at hl
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) (h.column_bounds hu _ _).1
  · have he := (h.collision hu j).summable.le_tsum k (fun _ _ => sq_nonneg _)
    nlinarith [sq_nonneg (1 - (coords U (A k) j j).re)]

omit [Nonempty K] in
include h hu in
lemma flow_entry (i : I) :
    hsSq (off id (coords U (A i))) + (∑ j, (coords U (A i) j j).re ^ 2) /
      (Fintype.card K : ℝ) = hsSq (A i) := by
  rw [← coords_hsSq hu (A i), hsSq_eq_sum, hsSq_eq_sum, ← add_div, ← sum_add_distrib]
  refine congrArg (· / (Fintype.card K : ℝ)) (sum_congr rfl fun j _ => ?_)
  have hp := (coords_mono U (h.positive i).nonneg)
  have hn : 0 ≤ coords U (A i) := by simpa [coords] using hp
  have hz := (Complex.nonneg_iff.mp ((Matrix.nonneg_iff_posSemidef.mp hn).diag_nonneg (i := j))).2
  have he : (coords U (A i) j j).re ^ 2 = Complex.normSq (coords U (A i) j j) := by
    rw [Complex.normSq_apply, ← hz]
    ring
  have hd : (coords U (A i) j j).re ^ 2 =
      ∑ k, if j = k then Complex.normSq (coords U (A i) j k) else 0 := by simp [he]
  rw [hd, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases hj : j = k <;> simp [off, hj]

include h hu in
/-- The complete off-diagonal mass and trace defect equal the
mean collision deficit over columns. -/
lemma flow_identity :
    flow A U id + loss A A =
      (∑ j, (1 - ∑' i, (coords U (A i) j j).re ^ 2)) / (Fintype.card K : ℝ) := by
  have hd := ((hasSum_sum (s := univ) (fun j _ => h.collision hu j))).div_const
    (Fintype.card K : ℝ)
  have he := ((h.flow_sum hu id).add hd).unique (show HasSum _ _ from
    h.mass.congr_fun (fun i => h.flow_entry hu i))
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sub_div,
    div_self (by positivity)]
  linarith only [he]

include h hu in
theorem error_le_flow : basisError A U ≤ flow A U id + loss A A := by
  rw [basisError, h.flow_identity hu]
  exact div_le_div_of_nonneg_right (sum_le_sum fun j _ => (h.collision_bounds hu j).1)
    (Nat.cast_nonneg _)

include h hu in
theorem flow_le_error (q : K → H) : flow A U q + loss A A ≤ 2 * basisError A U := by
  refine (add_le_add_left (h.flow_le_singleton hu q) _).trans ?_
  rw [basisError, h.flow_identity hu, ← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun j _ => (h.collision_bounds hu j).2)
    (Nat.cast_nonneg _)

end Measurement

end Mbl.TraceBasis
