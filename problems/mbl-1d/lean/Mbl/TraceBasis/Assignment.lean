module

public import Mbl.TraceBasis.Realization
public import Mathlib.Analysis.Convex.Birkhoff

/-!
# Assigning the dimensions of a prescribed partition

Squared overlaps of two unitary bases form a doubly stochastic
matrix. Its decomposition into permutations furnishes a matching
of columns with no more label disagreements than the trace loss.
Reorder the target columns using this matching to get equally sized
blocks for the next unitary rounding.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory
open scoped ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K]
    {V W : Matrix K K ℂ}

/-- A permutation costing no more than the average cost of a doubly
stochastic assignment. -/
theorem assignment {P : Matrix K K ℝ} (hp : P ∈ doublyStochastic ℝ K)
    (f : K → K → ℝ) :
    ∃ σ : Equiv.Perm K, ∑ j, f j (σ j) ≤ ∑ j, ∑ k, P j k * f j k := by
  obtain ⟨w, hw, hs, he⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hp
  obtain ⟨σ, _, hm⟩ := exists_min_image univ (fun τ : Equiv.Perm K => ∑ j, f j (τ j))
    univ_nonempty
  refine ⟨σ, ?_⟩
  have h (j : K) : ∑ k, P j k * f j k = ∑ τ, w τ * f j (τ j) := by
    rw [← he]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun τ _ => ?_
    simp [Equiv.toPEquiv_apply, mul_ite, ite_mul]
  simp_rw [h]
  rw [Finset.sum_comm (γ := K)]
  simp only [← Finset.mul_sum]
  have hh := sum_le_sum (s := univ) (fun τ _ => mul_le_mul_of_nonneg_left
    (hm τ (mem_univ _)) (hw τ))
  rwa [← Finset.sum_mul, hs, one_mul] at hh

/-- Rows correspond to W, columns to V. -/
def transition (V W : Matrix K K ℂ) : Matrix K K ℝ :=
  Matrix.of fun j k => Complex.normSq ((star V * W) k j)

lemma transition_mem (hv : V ∈ unitary (Matrix K K ℂ)) (hw : W ∈ unitary (Matrix K K ℂ)) :
    transition V W ∈ doublyStochastic ℝ K := by
  let X := star V * W
  have hx : X ∈ unitary (Matrix K K ℂ) := (unitary _).mul_mem (Unitary.star_mem hv) hw
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun _ _ => Complex.normSq_nonneg _, fun j => ?_, fun k => ?_⟩
  · change ∑ k, Complex.normSq (X k j) = 1
    rw [← Mbl.Localization.column_mass, (Unitary.mem_iff.mp hx).1]
    simp
  · have he := Mbl.Localization.column_mass (star X) k
    rw [star_star, (Unitary.mem_iff.mp hx).2] at he
    change ∑ j, Complex.normSq (X k j) = 1
    simpa [star_eq_conjTranspose, Complex.star_def] using he.symm

/-- Permuting the columns preserves unitarity. -/
lemma permute_unitary (hv : V ∈ unitary (Matrix K K ℂ)) (σ : Equiv.Perm K) :
    V.submatrix id σ ∈ unitary (Matrix K K ℂ) := by
  apply mem_unitaryGroup_iff.mpr
  rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
    ← star_eq_conjTranspose, (Unitary.mem_iff.mp hv).2, submatrix_id_id]

variable [DecidableEq I]

lemma permute_partition (V : Matrix K K ℂ) (m : K → I) (σ : Equiv.Perm K) :
    partition (V.submatrix id σ) (m ∘ σ) = partition V m := by
  funext i
  have hm : mask (m ∘ σ) i = (mask m i).submatrix σ σ := by
    ext j k
    by_cases h : j = k
    · subst k
      simp [mask]
    · simp [mask, h, σ.injective.ne h]
  rw [partition, hm, star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv, submatrix_id_id, ← star_eq_conjTranspose, partition]

lemma readout_probability (V W : Matrix K K ℂ) (m : K → I) (i : I) (j : K) :
    (coords W (partition V m i) j j).re =
      ∑ k, if m k = i then transition V W j k else 0 := by
  have he : coords W (partition V m i) =
      star (star V * W) * (mask m i * (star V * W)) := by
    simp only [coords, partition, star_mul, star_star, Matrix.mul_assoc]
  rw [he, Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [star_eq_conjTranspose (star V * W), conjTranspose_apply, mask, diagonal_mul]
  by_cases h : m k = i
  · rw [ite_eq_left h, one_mul, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re, ite_eq_left h]
    rfl
  · simp [h]

/-- The fraction of columns that must change labels to realize the
required ranks. -/
def mismatch (l m : K → I) : ℝ :=
  (∑ j, if m j = l j then (0 : ℝ) else 1) / Fintype.card K

theorem match_labels (hv : V ∈ unitary (Matrix K K ℂ)) (hw : W ∈ unitary (Matrix K K ℂ))
    (m l : K → I) :
    ∃ σ : Equiv.Perm K, mismatch l (m ∘ σ) ≤ loss (partition V m) (partition W l) := by
  have hp := transition_mem hv hw
  let f (j k : K) : ℝ := if m k = l j then 0 else 1
  obtain ⟨σ, he⟩ := assignment hp f
  refine ⟨σ, ?_⟩
  have hr (j : K) : ∑ k, transition V W j k * f j k =
      1 - (coords W (partition V m (l j)) j j).re := by
    rw [readout_probability, ← sum_row_of_mem_doublyStochastic hp j, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : m k = l j <;> simp [f, h]
  simp_rw [hr] at he
  rw [mismatch, loss_partition _ hw]
  exact div_le_div_of_nonneg_right he (Nat.cast_nonneg _)

end Mbl.TraceBasis
