module

public import Quench.Pairings.Matching

/-!
# Reconnecting a bond by exchanging two sites of the same parity
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Bethe.Pairings

open Four
open scoped Classical

variable {n m : ℕ}

variable (A : Matching n) (i : Fin (2*n))

/-- Conjugation by the swap of the right endpoint with the old
partner on the left. This definition includes an already matched bond. -/
def stitch (k : Fin (2*n)) :=
  Equiv.swap i (A.pair (prev i)) (A.pair (Equiv.swap i (A.pair (prev i)) k))

theorem stitch_twice (k : Fin (2*n)) : stitch A i (stitch A i k) = k := by
  simp [stitch]

theorem stitch_parity (k : Fin (2*n)) : (stitch A i k).val % 2 ≠ k.val % 2 := by
  have he : i.val % 2 = (A.pair (prev i)).val % 2 := by
    have := prev_parity i
    have := A.parity (prev i)
    omega
  have hs (j : Fin (2*n)) :
      (Equiv.swap i (A.pair (prev i)) j).val % 2 = j.val % 2 := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> simp_all
  have h := A.parity (Equiv.swap i (A.pair (prev i)) k)
  rw [hs] at h
  rw [stitch,hs]
  exact h

theorem stitch_left : stitch A i (prev i) = i := by
  rw [stitch,Equiv.swap_apply_of_ne_of_ne (prev_ne i) (A.fixed _).symm,Equiv.swap_apply_right]

theorem stitch_right : stitch A i i = prev i := by
  simpa only [stitch_left] using stitch_twice A i (prev i)

theorem stitch_partners : stitch A i (A.pair (prev i)) = A.pair i := by
  rw [stitch,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne (A.fixed i)
    (A.injective.ne (prev_ne i).symm)]

theorem stitch_partners' : stitch A i (A.pair i) = A.pair (prev i) := by
  simpa only [stitch_partners] using stitch_twice A i (A.pair (prev i))

/-- An untouched endpoint and its partner both avoid the chosen bond. -/
def Away (k : Fin (2*n)) :=
  k ≠ prev i ∧ k ≠ i ∧ k ≠ A.pair (prev i) ∧ k ≠ A.pair i

theorem cases_site (k : Fin (2*n)) : k = prev i ∨ k = i ∨ k = A.pair (prev i) ∨
    k = A.pair i ∨ Away A i k := by unfold Away; tauto

theorem stitch_other {k : Fin (2*n)} (hk : Away A i k) :
    stitch A i k = A.pair k := by
  rw [stitch,Equiv.swap_apply_of_ne_of_ne hk.2.1 hk.2.2.1,
    Equiv.swap_apply_of_ne_of_ne (mt (A.pair_eq k i).mp hk.2.2.2) (A.injective.ne hk.1)]

theorem away_pair {k : Fin (2*n)} (hk : Away A i k) : Away A i (A.pair k) := by
  exact ⟨mt (A.pair_eq _ _).mp hk.2.2.1,mt (A.pair_eq _ _).mp hk.2.2.2,
    A.injective.ne hk.1,A.injective.ne hk.2.1⟩

theorem arc_symmetric {a b c d : Fin m} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) : (arc a b c ↔ arc a b d) ↔ (arc c d a ↔ arc c d b) := by
  unfold arc
  split_ifs <;> omega

theorem arc_neighbours {a b : Fin m} (j : Fin m)
    (ha : a ≠ prev j) (ha' : a ≠ j) (hb : b ≠ prev j) (hb' : b ≠ j) :
    arc a b (prev j) ↔ arc a b j := by
  rw [arc_symmetric ha ha' hb hb']
  simp [arc_adjacent,ha,ha',hb,hb']

end Quench.Bethe.Pairings
end
