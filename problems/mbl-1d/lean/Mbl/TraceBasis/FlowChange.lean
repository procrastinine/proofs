module

public import Mbl.TraceBasis.Flow

/-!
# Stability of transitions under basis changes

For any grouping of the coordinates, moving the basis by a small
normalized squared distance adds at most eight times that distance
to twice the old transition mass. The bound is independent of the
number of groups and of the number of measurement outcomes.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory MeasureTheory
open scoped ComplexOrder MatrixOrder

variable {K I H : Type*} [Fintype K] [DecidableEq K] [DecidableEq H]
    {A : I → Matrix K K ℂ} {U V : Matrix K K ℂ}

lemma Measurement.square_le (h : Measurement A) (i : I) : A i * A i ≤ A i := by
  let W : Matrix K K ℂ := (h.positive i).isHermitian.eigenvectorUnitary
  have hw : W ∈ unitary (Matrix K K ℂ) := (h.positive i).isHermitian.eigenvectorUnitary.prop
  have he : coords W (A i) = realDiag (fun j => h.weight (i,j)) :=
    coords_spectral (h.positive i).isHermitian
  have hl : coords W (A i * A i) ≤ coords W (A i) := by
    rw [coords_mul hw, he, realDiag, diagonal_mul_diagonal]
    simp only [← Complex.ofReal_mul]
    refine realDiag_mono (d := fun j => h.weight (i,j) * h.weight (i,j))
      (e := fun j => h.weight (i,j)) fun j => ?_
    exact mul_le_of_le_one_right (h.weight_nonneg _) (h.weight_le_one _)
  simpa only [coords_inv hw] using coords_mono (star W) hl

/-- The ordinary trace of a quadratic form, divided by dimension. -/
def quadratic (A X : Matrix K K ℂ) : ℝ :=
  (trace (coords X A)).re / (Fintype.card K : ℝ)

lemma Measurement.square_cost (h : Measurement A) (X : Matrix K K ℂ) (i : I) :
    hsSq (A i * X) ≤ quadratic (A i) X := by
  have hl := coords_mono X (h.square_le i)
  have he : star (A i * X) * (A i * X) = coords X (A i * A i) := by
    rw [star_mul, (h.positive i).isHermitian.isSelfAdjoint.star_eq, coords]
    simp only [Matrix.mul_assoc]
  rw [hsSq, he, quadratic, trace, trace, Complex.re_sum, Complex.re_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => diagonal_le hl _) (Nat.cast_nonneg _)

lemma Measurement.quadratic_sum (h : Measurement A) (X : Matrix K K ℂ) :
    HasSum (fun i => quadratic (A i) X) (hsSq X) := by
  have ht := (h.total.mul_left (star X)).mul_right X
  rw [mul_one] at ht
  exact (Complex.hasSum_re ht.matrix_trace).div_const _

omit [DecidableEq K] in
lemma hsSq_negative (X : Matrix K K ℂ) : hsSq (-X) = hsSq X := by
  rw [hsSq, hsSq, star_neg, neg_mul_neg]

omit [DecidableEq K] in
lemma hsSq_starred (X : Matrix K K ℂ) : hsSq (star X) = hsSq X := by
  rw [hsSq, hsSq, star_star, trace_mul_comm]

lemma coords_change {B : Matrix K K ℂ} (hb : B.IsHermitian)
    (hu : U ∈ unitary (Matrix K K ℂ)) (hv : V ∈ unitary (Matrix K K ℂ)) :
    hsSq (coords U B - coords V B) ≤ 4 * hsSq (B * (U - V)) := by
  let Z := B * (U - V)
  have he : coords U B - coords V B = star U * Z - -(star Z * V) := by
    unfold Z
    rw [star_mul, hb.isSelfAdjoint.star_eq, star_sub, sub_neg_eq_add]
    simp only [coords, mul_sub, sub_mul, Matrix.mul_assoc]
    abel
  rw [he]
  refine (hsSq_sub_le _ _).trans ?_
  rw [hsSq_unitary_mul (Unitary.star_mem hu), hsSq_negative, hsSq_mul_unitary hv, hsSq_starred]
  change 2 * hsSq Z + 2 * hsSq Z ≤ 4 * hsSq Z
  linarith

/-- Changing the basis need not preserve the assigned labels.
The estimate depends only on the coordinate grouping itself. -/
theorem Measurement.flow_change [Nonempty K] (h : Measurement A)
    (hu : U ∈ unitary (Matrix K K ℂ)) (hv : V ∈ unitary (Matrix K K ℂ)) (q : K → H) :
    flow A U q ≤ 2 * flow A V q + 8 * hsSq (U - V) := by
  refine hasSum_le ?_ (h.flow_sum hu q) (((h.flow_sum hv q).mul_left 2).add
    ((h.quadratic_sum (U - V)).mul_left 8))
  intro i
  let X := coords U (A i)
  let Y := coords V (A i)
  have he := hsSq_sub_le (off q Y) (off q Y - off q X)
  rw [sub_sub_cancel, ← neg_sub (off q X), hsSq_negative, ← off_sub] at he
  have hz : hsSq (off q (X - Y)) ≤ 4 * quadratic (A i) (U - V) :=
    (hsSq_off _ _).trans ((coords_change (h.positive i).isHermitian hu hv).trans
      (mul_le_mul_of_nonneg_left (h.square_cost _ _) (by norm_num)))
  change hsSq (off q X) ≤ 2 * hsSq (off q Y) + 8 * quadratic (A i) (U - V)
  linarith only [he, hz]

end Mbl.TraceBasis
