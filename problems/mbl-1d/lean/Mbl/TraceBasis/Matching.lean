module

public import Mbl.TraceBasis.BlockPolar

/-!
# Aligning a unitary basis with prescribed projectors

A basis whose labeled measurement nearly agrees with a given
projective partition can be changed to realize it exactly. The
fraction of changed labels is at most the original trace loss, while
the mean squared distance between corresponding columns is at most
four times that loss. When the ranks already match, no relabeling
is needed and the constant is two.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory
open scoped ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K]
    {U V W Y : Matrix K K ℂ}

/-- Squared normalized Hilbert-Schmidt distance from column overlaps. -/
lemma unitary_error (hu : U ∈ unitary (Matrix K K ℂ)) (hw : W ∈ unitary (Matrix K K ℂ)) :
    hsSq (U - W) =
      2 * ((∑ j, (1 - ((star U * W) j j).re)) / (Fintype.card K : ℝ)) := by
  rw [hsSq, ← mul_div_assoc, trace, Complex.re_sum, Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  have he : ((star W * U) j j).re = ((star U * W) j j).re := by
    rw [show star W * U = star (star U * W) by rw [star_mul, star_star],
      star_eq_conjTranspose (star U * W), conjTranspose_apply, Complex.star_def, Complex.conj_re]
  rw [Matrix.diag_apply, star_sub, sub_mul, mul_sub, mul_sub,
    (Unitary.mem_iff.mp hu).1, (Unitary.mem_iff.mp hw).1]
  simp only [Matrix.sub_apply, Complex.sub_re, Matrix.one_apply_eq, Complex.one_re, he]
  ring

variable [DecidableEq I] {m : K → I} {P : I → Matrix K K ℂ}

lemma Preserves.commutes (h : Preserves m Y) (i : I) : Commute Y (mask m i) := by
  change Y * mask m i = mask m i * Y
  ext j k
  rw [mask, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hj : m j = m k
  · rw [hj, mul_comm]
  · rw [h _ _ hj, zero_mul, mul_zero]

lemma Preserves.partition_eq (h : Preserves m Y) (hy : Y ∈ unitary (Matrix K K ℂ))
    (V : Matrix K K ℂ) : partition (V * Y) m = partition V m := by
  funext i
  rw [partition, partition, star_mul, Matrix.mul_assoc V Y, (h.commutes i).eq]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc (V * mask m i) Y, (Unitary.mem_iff.mp hy).2, mul_one]

/-- Alignment with unchanged labels if the target has the desired ranks. -/
theorem align_blocks (hv : V ∈ unitary (Matrix K K ℂ)) (hw : W ∈ unitary (Matrix K K ℂ))
    (m : K → I) :
    ∃ U ∈ unitary (Matrix K K ℂ), partition U m = partition V m ∧
      hsSq (U - W) ≤ 2 * loss (partition V m) (partition W m) := by
  obtain ⟨Y, hy, hp, he⟩ := block_polar ((unitary _).mul_mem (Unitary.star_mem hv) hw) m
  have hu : V * Y ∈ unitary (Matrix K K ℂ) := (unitary _).mul_mem hv hy
  refine ⟨V * Y, hu, hp.partition_eq hy V, ?_⟩
  rw [unitary_error hu hw, loss_partition _ hw]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun j _ => sub_le_sub_left ?_ 1) (Nat.cast_nonneg _)) (by norm_num)
  rw [star_mul V Y, Matrix.mul_assoc, readout_probability]
  exact he j

lemma Measurement.relabel (h : Measurement P) (hw : W ∈ unitary (Matrix K K ℂ))
    (l m : K → I) :
    loss P (partition W m) ≤ loss P (partition W l) + mismatch l m := by
  rw [loss_partition _ hw, loss_partition _ hw, mismatch, ← add_div, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
  by_cases he : m j = l j
  · simp [he]
  · rw [ite_eq_right he]
    linarith [(h.column_bounds hw (m j) j).1, (h.column_bounds hw (l j) j).2]

/-- Realize P exactly by a basis close to W. The ranks can differ.
The same choice controls the fraction of relabeled columns and the
mean squared distance between old and new basis vectors. -/
theorem Projective.matchBasis (h : Projective P) (hw : W ∈ unitary (Matrix K K ℂ))
    (l : K → I) :
    ∃ (U : Matrix K K ℂ) (m : K → I), U ∈ unitary (Matrix K K ℂ) ∧ partition U m = P ∧
      mismatch l m ≤ loss P (partition W l) ∧ hsSq (U - W) ≤ 4 * loss P (partition W l) := by
  obtain ⟨V, r, hv, hr⟩ := h.realize
  obtain ⟨σ, hs⟩ := match_labels hv hw r l
  rw [hr] at hs
  obtain ⟨U, hu, he, hb⟩ := align_blocks (permute_unitary hv σ) hw (r ∘ σ)
  rw [permute_partition, hr] at he hb
  exact ⟨U, r ∘ σ, hu, he, hs, by linarith [h.relabel hw l (r ∘ σ)]⟩

end Mbl.TraceBasis
