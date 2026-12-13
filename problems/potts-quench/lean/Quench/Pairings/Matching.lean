module

public import Quench.Waves.Sites

/-!
# Noncrossing perfect matchings of the doubled ring
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Bethe.Pairings

open Four
open scoped Classical

variable {n m : ℕ}

/-- The closed arc which starts at `i` and moves forward to `j`. -/
def arc (i j k : Fin m) : Prop :=
  if i ≤ j then i ≤ k ∧ k ≤ j else i ≤ k ∨ k ≤ j

/-- The last field says that a chord separates complete pairs on its two sides. -/
@[ext] structure Matching (n : ℕ) where
  pair : Fin (2*n) → Fin (2*n)
  involutive : Function.Involutive pair
  fixed : ∀ i, pair i ≠ i
  parity : ∀ i, (pair i).val % 2 ≠ i.val % 2
  interval : ∀ i j, arc i (pair i) j ↔ arc i (pair i) (pair j)

instance : DecidableEq (Matching n) := Classical.decEq _
instance : Fintype (Matching n) := Fintype.ofInjective Matching.pair
  (fun _ _ h => Matching.ext h)

@[simp] theorem Matching.twice (A : Matching n) (i : Fin (2*n)) :
    A.pair (A.pair i) = i := A.involutive i

theorem Matching.injective (A : Matching n) : Function.Injective A.pair :=
  A.involutive.injective

theorem Matching.pair_eq (A : Matching n) (i j : Fin (2*n)) :
    A.pair i = j ↔ i = A.pair j := A.involutive.eq_iff

@[simp] theorem arc_start (i j : Fin m) : arc i j i := by unfold arc; split <;> omega
@[simp] theorem arc_end (i j : Fin m) : arc i j j := by unfold arc; split <;> omega

theorem arc_adjacent (i k : Fin m) :
    arc (prev i) i k ↔ k = prev i ∨ k = i := by
  have he : (finRotate m (prev i)).val = i.val := by rw [prev,Equiv.apply_symm_apply]
  rw [rotate_val] at he
  unfold arc
  split_ifs at he ⊢ <;> omega

theorem arc_reverse (i k : Fin m) : arc i (prev i) k := by
  have he : (finRotate m (prev i)).val = i.val := by rw [prev,Equiv.apply_symm_apply]
  rw [rotate_val] at he
  unfold arc
  split_ifs at he ⊢ <;> omega

theorem prev_parity (i : Fin (2*n)) : (prev i).val % 2 ≠ i.val % 2 := by
  have he : (finRotate (2*n) (prev i)).val = i.val := by rw [prev,Equiv.apply_symm_apply]
  rw [rotate_val] at he
  split at he <;> omega

theorem prev_ne (i : Fin (2*n)) : prev i ≠ i := by
  intro h
  exact prev_parity i (congrArg (fun j => j.val % 2) h)

def mate (k : Fin (2*n)) := site ((sites n).symm k).1 (!((sites n).symm k).2)

@[simp] theorem mate_first (j : Fin n) : mate (site j false) = site j true := by
  simp [mate,← sites_apply]

@[simp] theorem mate_second (j : Fin n) : mate (site j true) = site j false := by
  simp [mate,← sites_apply]

theorem mate_twice (k : Fin (2*n)) : mate (mate k) = k := by
  apply sites_cases _ k
  intro j b
  cases b <;> simp

theorem mate_parity (k : Fin (2*n)) : (mate k).val % 2 ≠ k.val % 2 := by
  apply sites_cases _ k
  intro j b
  cases b
  · rw [mate_first]
    simp [site]
  rw [mate_second]
  simp [site]

theorem mate_interval (k l : Fin (2*n)) :
    arc k (mate k) l ↔ arc k (mate k) (mate l) := by
  apply sites_cases _ k
  intro j b
  have hp : prev (site j true) = site j false :=
    (finRotate _).symm_apply_eq.mpr (next_first j).symm
  cases b
  · rw [mate_first]
    have ha (k) : arc (site j false) (site j true) k ↔ k = site j false ∨ k = site j true := by
      simpa only [hp] using arc_adjacent (site j true) k
    have he : Function.Involutive (mate (n := n)) := mate_twice
    rw [ha,ha,he.eq_iff,he.eq_iff,mate_first,mate_second,or_comm]
  have ht (k) : arc (site j true) (site j false) k := by
    rw [← hp]
    exact arc_reverse _ _
  rw [mate_second,iff_of_true (ht _) (ht _)]

/-- Every arrow at a site is matched directly to the other arrow at that site. -/
def short (n : ℕ) : Matching n where
  pair := mate
  involutive := mate_twice
  fixed i h := mate_parity i (congrArg (fun j => j.val % 2) h)
  parity := mate_parity
  interval := mate_interval

@[simp] theorem short_first (j : Fin n) :
    (short n).pair (site j false) = site j true := mate_first j

@[simp] theorem short_second (j : Fin n) :
    (short n).pair (site j true) = site j false := mate_second j

end Quench.Bethe.Pairings
end
