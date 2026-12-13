module

public import Monitored.Weights
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Differences on uniform subsets

The difference on going from k to k+1 occupied bonds is the
average of the individual differences. This identity can be
iterated on the smaller row, preserving the averaging law.
-/

@[expose] public section
noncomputable section

open Finset

namespace Monitored.Row

variable {E : Type*} [DecidableEq E] {s : Finset E} {n k : ℕ}

def level (s : Finset E) (f : Finset E → ℝ) (k : ℕ) :=
  (∑ t ∈ s.powersetCard k, f t) / (s.card.choose k : ℝ)

def addOne (e : E) (f : Finset E → ℝ) (t : Finset E) := f (insert e t)
def change (e : E) (f : Finset E → ℝ) (t : Finset E) := f (insert e t) - f t

theorem without (s : Finset E) (k : ℕ) (f : Finset E → ℝ) :
    ∑ e ∈ s, ∑ t ∈ (s.erase e).powersetCard k, f t =
    ((s.card-k:ℕ):ℝ) * ∑ t ∈ s.powersetCard k, f t := by
  have h (e : E) : (s.erase e).powersetCard k =
      (s.powersetCard k).filter (e ∉ ·) := by
    ext t
    simp [mem_powersetCard, subset_erase, and_assoc, and_comm]
  simp_rw [h, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hs,hk⟩ := mem_powersetCard.mp ht
  rw [← sum_filter, filter_notMem_eq_sdiff, sum_const, nsmul_eq_mul,
    card_sdiff_of_subset hs, hk]

theorem present (e : E) (he : e ∈ s) (k : ℕ) (f : Finset E → ℝ) :
    ∑ t ∈ (s.erase e).powersetCard k, f (insert e t) =
    ∑ t ∈ s.powersetCard (k+1) with e ∈ t, f t := by
  refine sum_bij' (fun t _ => insert e t) (fun t _ => t.erase e) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp ht
    obtain ⟨h₃,h₄⟩ := subset_erase.mp h₁
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset he h₃, by
      rw [card_insert_of_notMem h₄, h₂]⟩, mem_insert_self _ _⟩
  · intro t ht
    obtain ⟨h₁,h₂⟩ := mem_filter.mp ht
    obtain ⟨h₃,h₄⟩ := mem_powersetCard.mp h₁
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ h₃, by
      rw [card_erase_of_mem h₂, h₄]; omega⟩
  · intro t ht
    exact erase_insert (subset_erase.mp (mem_powersetCard.mp ht).1).2
  · intro t ht
    exact insert_erase (mem_filter.mp ht).2

theorem withOne (s : Finset E) (k : ℕ) (f : Finset E → ℝ) :
    ∑ e ∈ s, ∑ t ∈ (s.erase e).powersetCard k, f (insert e t) =
    ((k+1:ℕ):ℝ) * ∑ t ∈ s.powersetCard (k+1), f t := by
  rw [sum_congr rfl fun e he => present e he k f]
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hs,hk⟩ := mem_powersetCard.mp ht
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs, sum_const, nsmul_eq_mul, hk]

theorem size_erase (hs : s.card = n+1) {e : E} (he : e ∈ s) :
    (s.erase e).card = n := by rw [card_erase_of_mem he, hs]; omega

theorem level_erase (hs : s.card = n+1) (hk : k ≤ n) (f : Finset E → ℝ) :
    ∑ e ∈ s, level (s.erase e) f k = (n+1:ℝ) * level s f k := by
  simp only [level]
  have hh (e : E) (he : e ∈ s) :
      (∑ t ∈ (s.erase e).powersetCard k, f t) / (((s.erase e).card.choose k):ℝ) =
      (∑ t ∈ (s.erase e).powersetCard k, f t) / (n.choose k:ℝ) := by
    rw [size_erase hs he]
  rw [sum_congr rfl hh, ← Finset.sum_div, without, hs]
  have ha : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hb : 0 < ((n+1).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ n+1)
  have he : (n.choose k : ℝ) * (n+1:ℝ) =
      ((n+1).choose k : ℝ) * ((n+1-k:ℕ):ℝ) := by exact_mod_cast Nat.choose_mul_succ_eq n k
  field_simp
  linear_combination -(∑ t ∈ s.powersetCard k, f t) * he

theorem level_insert (hs : s.card = n+1) (hk : k ≤ n) (f : Finset E → ℝ) :
    ∑ e ∈ s, level (s.erase e) (addOne e f) k = (n+1:ℝ) * level s f (k+1) := by
  unfold level addOne
  have hh (e : E) (he : e ∈ s) :
      (∑ t ∈ (s.erase e).powersetCard k, f (insert e t)) / (((s.erase e).card.choose k):ℝ) =
      (∑ t ∈ (s.erase e).powersetCard k, f (insert e t)) / (n.choose k:ℝ) := by
    rw [size_erase hs he]
  rw [sum_congr rfl hh, ← Finset.sum_div, withOne, hs]
  have ha : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hb : 0 < ((n+1).choose (k+1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k+1 ≤ n+1)
  have he : (n+1:ℝ) * (n.choose k:ℝ) =
      ((n+1).choose (k+1) : ℝ) * ((k+1:ℕ):ℝ) := by exact_mod_cast Nat.add_one_mul_choose_eq n k
  field_simp
  linear_combination -(∑ t ∈ s.powersetCard (k+1), f t) * he

theorem level_change (s : Finset E) (e : E) (k : ℕ) (f : Finset E → ℝ) :
    level s (change e f) k = level s (addOne e f) k - level s f k := by
  simp [level, change, addOne, sum_sub_distrib, sub_div]

theorem first (hs : s.card = n+1) (hk : k ≤ n) (f : Finset E → ℝ) :
    ∑ e ∈ s, level (s.erase e) (change e f) k = (n+1:ℝ) * diff (level s f) k := by
  simp_rw [level_change, sum_sub_distrib]
  rw [level_insert hs hk, level_erase hs hk, diff, mul_sub]

theorem second (hs : s.card = n+2) (hk : k ≤ n) (f : Finset E → ℝ) :
    ∑ e ∈ s, ∑ i ∈ s.erase e, level ((s.erase e).erase i) (change i (change e f)) k =
      (n+1:ℝ) * (n+2:ℝ) * diff (diff (level s f)) k := by
  rw [sum_congr rfl fun e he => first (size_erase hs he) hk (change e f), ← mul_sum]
  simp only [diff, sum_sub_distrib]
  rw [first hs (by omega : k+1 ≤ n+1), first hs (by omega : k ≤ n+1)]
  unfold diff
  push_cast
  ring

end Monitored.Row
