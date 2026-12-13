module

public import Mbl.TraceBasis.Polar

/-!
# Positive measurements and exact projective partitions

The outcome set can be infinite. A projective partition assigns
orthogonal subspaces to the outcomes. Given a basis and one label
per column, grouping columns with the same label gives such a
partition. Against any measurement its normalized trace loss is the
average error probability on the labeled columns.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory
open scoped ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K]

/-- A positive operator valued measurement with arbitrary outcome set I. -/
structure Measurement (A : I → Matrix K K ℂ) : Prop where
  positive : ∀ i, (A i).PosSemidef
  total : HasSum A 1

/-- A projective measurement, including possible zero outcomes. -/
structure Projective (A : I → Matrix K K ℂ) : Prop extends Measurement A where
  idempotent : ∀ i, A i * A i = A i
  orthogonal : ∀ i j, i ≠ j → A i * A j = 0

/-- Normalized trace loss. For A = Q this measures the total failure
of idempotence. For projective Q this is the error of A on the uniform
mixture of an orthonormal basis adapted to Q. -/
def loss (A Q : I → Matrix K K ℂ) : ℝ :=
  (∑' i, (trace ((1 - A i) * Q i)).re) / (Fintype.card K : ℝ)

variable {A : I → Matrix K K ℂ} {U : Matrix K K ℂ}

omit [Fintype K] in
theorem Measurement.of_finite [Fintype I] (ha : ∀ i, (A i).PosSemidef)
    (h : ∑ i, A i = 1) : Measurement A :=
  ⟨ha, h ▸ hasSum_fintype A⟩

omit [Fintype K] in
lemma Measurement.sum_le (h : Measurement A) (s : Finset I) : ∑ i ∈ s, A i ≤ 1 :=
  (h.total.summable.sum_le_tsum s (fun i _ => (h.positive i).nonneg)).trans_eq h.total.tsum_eq

omit [Fintype K] in
lemma Measurement.le_one (h : Measurement A) (i : I) : A i ≤ 1 := by
  classical
  simpa using h.sum_le {i}

lemma Projective.loss_self (h : Projective A) : loss A A = 0 := by
  simp [loss, sub_mul, h.idempotent]

variable [DecidableEq I]

/-- Diagonal projection onto the columns with label i. -/
def mask (l : K → I) (i : I) : Matrix K K ℂ :=
  diagonal (fun j => if l j = i then 1 else 0)

/-- Group columns of U by their labels. -/
def partition (U : Matrix K K ℂ) (l : K → I) (i : I) : Matrix K K ℂ :=
  U * mask l i * star U

lemma mask_total (l : K → I) : HasSum (mask l) 1 := by
  have he : ∑ i ∈ univ.image l, mask l i = 1 := by
    ext a b
    by_cases h : a = b
    · subst b
      simp [Matrix.sum_apply, mask]
    · simp [Matrix.sum_apply, mask, h]
  rw [← he]
  refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
  ext a b
  have hn : l a ≠ i := fun h => hi (mem_image.mpr ⟨a, mem_univ _, h⟩)
  simp [mask, diagonal_apply, hn]

lemma partition_coords (hU : U ∈ unitary (Matrix K K ℂ)) (l : K → I) (i : I) :
    coords U (partition U l i) = mask l i := by
  rw [partition, coords, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    (Unitary.mem_iff.mp hU).1, one_mul, Matrix.mul_assoc, (Unitary.mem_iff.mp hU).1, mul_one]

/-- Any unitary basis and outcome labeling give an exact partition. -/
theorem partition_projective (hU : U ∈ unitary (Matrix K K ℂ)) (l : K → I) :
    Projective (partition U l) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    have hm : (mask l i).PosSemidef := by
      refine PosSemidef.diagonal fun j => ?_
      split <;> simp
    exact hm.mul_mul_conjTranspose_same U
  · have ht := ((mask_total l).mul_left U).mul_right (star U)
    rwa [mul_one, (Unitary.mem_iff.mp hU).2] at ht
  · intro i
    apply coords_injective hU
    rw [coords_mul hU, partition_coords hU, mask, diagonal_mul_diagonal]
    congr 1
    funext j
    split <;> simp
  · intro i j hij
    apply coords_injective hU
    rw [coords_mul hU, partition_coords hU, partition_coords hU, mask, mask,
      diagonal_mul_diagonal, coords, mul_zero, zero_mul]
    ext a b
    by_cases h : l a = i
    · simp [diagonal_apply, h, hij]
    · simp [diagonal_apply, h]

lemma trace_partition (B U : Matrix K K ℂ) (l : K → I) (i : I) :
    (trace (B * partition U l i)).re =
      ∑ j, if l j = i then (coords U B j j).re else 0 := by
  rw [partition, trace_mul_cycle', ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp only [trace, Complex.re_sum, Matrix.diag_apply, mask, Matrix.mul_diagonal, coords]
  exact sum_congr rfl fun j _ => by split <;> simp

/-- The loss on a partition is the column average of the errors. -/
theorem loss_partition (A : I → Matrix K K ℂ) (hU : U ∈ unitary (Matrix K K ℂ))
    (l : K → I) :
    loss A (partition U l) =
      (∑ j, (1 - (coords U (A (l j)) j j).re)) / (Fintype.card K : ℝ) := by
  unfold loss
  congr 1
  have he (i : I) : (trace ((1 - A i) * partition U l i)).re =
      ∑ j, if l j = i then (1 - (coords U (A (l j)) j j).re) else 0 := by
    rw [trace_partition, coords_sub, coords_one hU]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : l j = i <;> simp [h]
  simp_rw [he]
  exact (hasSum_sum (fun j _ => hasSum_ite_eq' (l j)
    (1 - (coords U (A (l j)) j j).re))).tsum_eq

end Mbl.TraceBasis
