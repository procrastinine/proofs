module

public import Mathlib.MeasureTheory.Measure.Real

/-!
# Uniform limits of integer-valued measurements

If finite laws approximate every event with a common error bound, their
limit is countably additive. Indeed, for a fixed approximation, finitely
many members of any countable union already contain all the outcomes
of the approximation that lie in the union.
-/

@[expose] public section

namespace Mbl.Heisenberg.Transfer

open Finset MeasureTheory Filter
open scoped Classical Topology ENNReal

private lemma equal_of_close {a b : ℝ} (h : ∀ ε : ℝ, 0 < ε → |a-b| ≤ ε) : a = b := by
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  exact le_of_forall_pos_le_add fun ε hε => by simpa using h ε hε

private lemma finite_cover {I : Type} [Fintype I] (n : I → ℤ) (A : ℕ → Set ℤ) :
    ∀ᶠ s : Finset ℕ in atTop, ∀ i, n i ∈ ⋃ j ∈ s, A j ↔ n i ∈ ⋃ j, A j := by
  apply Filter.eventually_all.mpr
  intro i
  by_cases hi : n i ∈ ⋃ j, A j
  · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hi
    filter_upwards [eventually_ge_atTop ({j} : Finset ℕ)] with s hs
    exact ⟨fun _ => hi,fun _ => Set.mem_iUnion₂.mpr ⟨j,hs (mem_singleton_self _),hj⟩⟩
  · filter_upwards with s
    exact ⟨fun h => by
      obtain ⟨j,_,hj⟩ := Set.mem_iUnion₂.mp h
      exact Set.mem_iUnion.mpr ⟨j,hj⟩,fun h => (hi h).elim⟩

/-- Uniform approximation over events by finite probability distributions
gives an actual probability measure on all integers. Labels in a finite
distribution need not be distinct. -/
theorem exists_law {p : Set ℤ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (n : I → ℤ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ A : Set ℤ, |p A - ∑ i, if n i ∈ A then w i else 0| ≤ ε) :
    ∃ μ : Measure ℤ, IsProbabilityMeasure μ ∧ μ.real = p := by
  have nonneg (A : Set ℤ) : 0 ≤ p A := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨I,fi,w,n,hw,_,ha⟩ := h ε hε
    have hs : 0 ≤ ∑ i, if n i ∈ A then w i else 0 :=
      sum_nonneg fun i _ => by split <;> simp [hw i]
    linarith only [hs,(abs_le.mp (ha A)).1]
  have empty : p ∅ = 0 := by
    refine equal_of_close fun ε hε => ?_
    obtain ⟨I,fi,w,n,_,_,ha⟩ := h ε hε
    simpa using ha ∅
  have full : p Set.univ = 1 := by
    refine equal_of_close fun ε hε => ?_
    obtain ⟨I,fi,w,n,_,hw,ha⟩ := h ε hε
    simpa [hw] using ha Set.univ
  have add {A B : Set ℤ} (hd : Disjoint A B) : p (A ∪ B) = p A + p B := by
    refine equal_of_close fun ε hε => ?_
    obtain ⟨I,fi,w,n,_,_,ha⟩ := h (ε/3) (by positivity)
    let q (S : Set ℤ) := ∑ i, if n i ∈ S then w i else 0
    have he : q (A ∪ B) = q A + q B := by
      unfold q
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : n i ∈ A
      · simp [hi,Set.disjoint_left.mp hd hi]
      · simp [hi]
    have hu : |p (A ∪ B) - q (A ∪ B)| ≤ ε/3 := ha _
    have hA : |p A-q A| ≤ ε/3 := ha A
    have hB : |p B-q B| ≤ ε/3 := ha B
    rw [he] at hu
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hu,abs_le.mp hA,abs_le.mp hB]
  have countable (A : ℕ → Set ℤ) (hd : Pairwise (fun i j => Disjoint (A i) (A j))) :
      HasSum (fun j => p (A j)) (p (⋃ j, A j)) := by
    have finite (s : Finset ℕ) : ∑ j ∈ s, p (A j) = p (⋃ j ∈ s, A j) := by
      induction s using Finset.induction_on with
      | empty => simp [empty]
      | @insert j s hj ih =>
        rw [sum_insert hj,ih,set_biUnion_insert,add]
        exact Set.disjoint_iUnion_right.mpr fun k =>
          Set.disjoint_iUnion_right.mpr fun hk => hd (fun he => hj (he.symm ▸ hk))
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨I,fi,w,n,_,_,ha⟩ := h (ε/3) (by positivity)
    filter_upwards [finite_cover n A] with s hs
    have he : (∑ i, if n i ∈ ⋃ j ∈ s, A j then w i else 0) =
        ∑ i, if n i ∈ ⋃ j, A j then w i else 0 := by
      refine sum_congr rfl fun i _ => ?_
      simp only [hs i]
    have hu := ha (⋃ j ∈ s, A j)
    rw [he] at hu
    rw [Real.dist_eq,finite,abs_lt]
    constructor <;> linarith only [hε,abs_le.mp hu,abs_le.mp (ha (⋃ j, A j))]
  let m := fun (A : Set ℤ) (_ : MeasurableSet A) => ENNReal.ofReal (p A)
  have m₀ : m ∅ MeasurableSet.empty = 0 := by simp [m,empty]
  have mU : ∀ ⦃A : ℕ → Set ℤ⦄ (hm : ∀ i, MeasurableSet (A i)),
      Pairwise (fun i j => Disjoint (A i) (A j)) →
        m (⋃ i, A i) (MeasurableSet.iUnion hm) = ∑' i, m (A i) (hm i) := by
    intro A _ hd
    have hs := countable A hd
    simpa only [hs.tsum_eq] using
      ENNReal.ofReal_tsum_of_nonneg (fun j => nonneg (A j)) hs.summable
  let μ := Measure.ofMeasurable m m₀ mU
  have hμ (A : Set ℤ) : μ A = ENNReal.ofReal (p A) :=
    Measure.ofMeasurable_apply A (Set.to_countable A).measurableSet
  refine ⟨μ,⟨?_⟩,?_⟩
  · rw [hμ,full,ENNReal.ofReal_one]
  · funext A
    rw [Measure.real,hμ,ENNReal.toReal_ofReal (nonneg A)]

end Mbl.Heisenberg.Transfer
