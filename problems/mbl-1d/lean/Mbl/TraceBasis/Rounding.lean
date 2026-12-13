module

public import Mbl.TraceBasis.Frame

/-!
# Rounding positive measurements to projective partitions

Select one column per dimension among the scaled eigenvectors of
the effects. The polar unitary gives a new basis in which a column
selected with weight λ has success probability at least λ². The
total loss of a heaviest selection is at most twice the trace defect.
This estimate is independent of the number of outcomes.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory
open scoped ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K] {A : I → Matrix K K ℂ}

namespace Measurement

variable (h : Measurement A)

/-- A separate lower bound on the success probability for every
selected column, valid for any choice of distinct columns. -/
theorem column_success (e : K ↪ I × K) :
    ∃ U ∈ unitary (Matrix K K ℂ),
      ∀ j, h.weight (e j) ^ 2 ≤ (coords U (A (e j).1) j j).re := by
  obtain ⟨U, hu, hcol⟩ := polar_columns (h.selected_contraction e)
  refine ⟨U, hu, fun j => ?_⟩
  have hl := hcol j
  rw [h.selected_weight] at hl
  have he := diagonal_le (coords_mono U (h.selected_le e j)) j
  rw [outer_overlap] at he
  exact (pow_le_pow_left₀ (h.weight_nonneg _) hl 2).trans
    ((sq _).trans_le ((Complex.re_sq_le_normSq _).trans he))

variable [DecidableEq I]

/-- A projective measurement with loss at most twice the defect.
The assertion includes an explicit unitary realization of all the
projections and permits infinitely many outcomes. -/
theorem round (h : Measurement A) :
    ∃ (U : Matrix K K ℂ) (l : K → I), U ∈ unitary (Matrix K K ℂ) ∧
      Projective (partition U l) ∧ loss A (partition U l) ≤ 2 * loss A A := by
  obtain ⟨e, he⟩ := select_heavy K h.weight h.weight_nonneg h.weight_le_one h.total_weight
  obtain ⟨U, hu, hl⟩ := h.column_success e
  let l (j : K) := (e j).1
  refine ⟨U, l, hu, partition_projective hu l, ?_⟩
  rw [loss_partition _ hu, h.loss_self, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hb (j : K) : 1 - (coords U (A (l j)) j j).re ≤ 2 * (1 - h.weight (e j)) := by
    unfold l
    nlinarith [hl j, sq_nonneg (1 - h.weight (e j))]
  refine (Finset.sum_le_sum (fun j _ => hb j)).trans ?_
  rw [← Finset.mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left he _) (by norm_num)

/-- Finite outcome version stated entirely with finite sums.
This also covers an empty Hilbert space with the division convention
used for normalized trace. -/
theorem round_finite [Fintype I] (ha : ∀ i, (A i).PosSemidef) (hs : ∑ i, A i = 1) :
    ∃ (U : Matrix K K ℂ) (l : K → I), U ∈ unitary (Matrix K K ℂ) ∧
      Projective (partition U l) ∧
      (∑ i, (trace ((1 - A i) * partition U l i)).re) / (Fintype.card K : ℝ) ≤
        2 * ((∑ i, (trace (A i - A i * A i)).re) / (Fintype.card K : ℝ)) := by
  simpa only [loss, tsum_fintype, sub_mul, one_mul] using (of_finite ha hs).round

end Measurement

end Mbl.TraceBasis
