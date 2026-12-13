module

public import Mbl.Memory.Spectrum

/-!
# Selecting the heaviest columns of a tight frame

When the squared column norms lie in [0,1] and sum to the dimension,
selecting the largest D of them retains at least the sum of their
squares. The cutoff argument works also with infinitely many outcomes.
Summability makes every positive cutoff a finite selection problem.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Filter
open scoped Topology

variable {J : Type*} {f : J → ℝ}

/-- A summable nonnegative family attains a largest remaining value
whenever the remaining mass is positive. -/
lemma largest_outside (h0 : ∀ j, 0 ≤ f j) (hs : Summable f) (S : Finset J)
    (h : ∑ j ∈ S, f j < ∑' j, f j) :
    ∃ j ∉ S, ∀ k ∉ S, f k ≤ f j := by
  classical
  obtain ⟨i, hi, hp⟩ : ∃ i ∉ S, 0 < f i := by
    by_contra! hn
    exact h.ne' (tsum_eq_sum fun i hi => le_antisymm (hn i hi) (h0 i))
  have ht : Set.Finite {j | ¬ f j < f i} := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hp)
  let R := ht.toFinset \ S
  have hr (j : J) : j ∈ R ↔ f i ≤ f j ∧ j ∉ S := by simp [R]
  have hir : i ∈ R := (hr i).mpr ⟨le_rfl, hi⟩
  obtain ⟨j, hj, hm⟩ := exists_max_image R f ⟨i, hir⟩
  refine ⟨j, ((hr j).mp hj).2, fun k hk => ?_⟩
  rcases le_total (f k) (f i) with hl | hl
  · exact hl.trans (hm i hir)
  · exact hm k ((hr k).mpr ⟨hl, hk⟩)

/-- Select n largest positive weights, allowing ties. -/
lemma largest (h0 : ∀ j, 0 ≤ f j) (h1 : ∀ j, f j ≤ 1) (hs : Summable f)
    (n : ℕ) (hn : (n : ℝ) ≤ ∑' j, f j) :
    ∃ S : Finset J, S.card = n ∧ ∃ t : ℝ,
      (∀ i ∈ S, t ≤ f i) ∧ (∀ j ∉ S, f j ≤ t) := by
  classical
  induction n with
  | zero => exact ⟨∅, card_empty, 1, by simp, fun i _ => h1 i⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    obtain ⟨S, hS, t, ht, ht'⟩ := ih (by linarith)
    have hc := Finset.sum_le_sum (s := S) fun i _ => h1 i
    rw [sum_const, nsmul_eq_mul, mul_one, hS] at hc
    obtain ⟨i, hi, hmax⟩ := largest_outside h0 hs S (by linarith)
    refine ⟨insert i S, (card_insert_of_notMem hi).trans (congrArg Nat.succ hS), f i, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact le_rfl
      · exact (ht' i hi).trans (ht j hj)
    · intro j hj
      exact hmax j (fun h => hj (mem_insert_of_mem h))

lemma summable_sq (h0 : ∀ j, 0 ≤ f j) (h1 : ∀ j, f j ≤ 1) (hs : Summable f) :
    Summable (fun j => f j ^ 2) :=
  hs.of_nonneg_of_le (fun _ => sq_nonneg _) fun j => by nlinarith [h0 j, h1 j]

/-- Selection with the weights themselves as a fractional competitor. -/
theorem select_heavy (K : Type*) [Fintype K] (f : J → ℝ)
    (h0 : ∀ j, 0 ≤ f j) (h1 : ∀ j, f j ≤ 1)
    (hs : HasSum f (Fintype.card K : ℝ)) :
    ∃ e : K ↪ J, ∑' j, f j ^ 2 ≤ ∑ i, f (e i) := by
  classical
  obtain ⟨S, hS, t, ht, ht'⟩ := largest h0 h1 hs.summable _ hs.tsum_eq.ge
  have he (j : J) : f j ^ 2 - t * f j ≤ if j ∈ S then f j - t else 0 := by
    by_cases hj : j ∈ S
    · rw [ite_eq_left hj]
      nlinarith [mul_nonneg (sub_nonneg.mpr (ht j hj)) (sub_nonneg.mpr (h1 j))]
    · rw [ite_eq_right hj]
      nlinarith [mul_nonneg (h0 j) (sub_nonneg.mpr (ht' j hj))]
  let b : K ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hS])
  let e : K ↪ J := b.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  have hb : ∑ i, f (e i) = ∑ j ∈ S, f j :=
    (b.sum_comp (fun i => f i.val)).trans (sum_coe_sort S f)
  refine ⟨e, ?_⟩
  have hL := (summable_sq h0 h1 hs.summable).hasSum.sub (hs.mul_left t)
  have hR : HasSum (fun j => if j ∈ S then f j - t else 0) (∑ j ∈ S, (f j - t)) := by
    convert hasSum_sum_of_ne_finset_zero (s := S)
      (f := fun j => if j ∈ S then f j - t else 0) (fun j hj => by simp [hj]) using 1
    · exact sum_congr rfl fun j hj => by rw [ite_eq_left hj]
    · infer_instance
  have hh := hasSum_le he hL hR
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hS] at hh
  rw [hb]
  linarith

end Mbl.TraceBasis
