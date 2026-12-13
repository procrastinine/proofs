module

public import Quench.Pairings.Stitch

/-!
# Preservation of noncrossing when a short bond is imposed
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Bethe.Pairings

open Four
open scoped Classical

variable {n m : ℕ}

variable (A : Matching n) (i : Fin (2*n))

private theorem untouched {k : Fin (2*n)} (hk : Away A i k) (j : Fin (2*n)) :
    arc k (A.pair k) j ↔ arc k (A.pair k) (stitch A i j) := by
  have hp := away_pair A i hk
  have ha := arc_neighbours i hk.1 hk.2.1 hp.1 hp.2.1
  have hb := ((A.interval k (prev i)).symm.trans ha).trans (A.interval k i)
  rcases cases_site A i j with rfl|rfl|rfl|rfl|hj
  · rwa [stitch_left]
  · rw [stitch_right];exact ha.symm
  · rwa [stitch_partners]
  · rw [stitch_partners'];exact hb.symm
  rw [stitch_other A i hj]
  exact A.interval _ _

private theorem across {a b : Fin (2*n)}
    (he : (a = A.pair (prev i) ∧ b = A.pair i) ∨ (a = A.pair i ∧ b = A.pair (prev i)))
    (j : Fin (2*n)) : arc a b j ↔ arc a b (stitch A i j) := by
  have hn : arc a b (prev i) ↔ arc a b i := by
    by_cases h : A.pair (prev i) = i
    · have h' := (A.pair_eq _ _).mp h
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [h,← h'] <;> simp
    have h' : A.pair i ≠ prev i := fun e => h ((A.pair_eq _ _).mpr e.symm)
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact arc_neighbours i (A.fixed _) h h' (A.fixed _)
    exact arc_neighbours i h' (A.fixed _) (A.fixed _) h
  rcases cases_site A i j with rfl|rfl|rfl|rfl|hj
  · rwa [stitch_left]
  · rw [stitch_right];exact hn.symm
  · rw [stitch_partners]
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  · rw [stitch_partners']
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  rw [stitch_other A i hj]
  have hp := away_pair A i hj
  have hm : arc j (A.pair j) a ↔ arc j (A.pair j) b := by
    have h := untouched A i hj (A.pair (prev i))
    rw [stitch_partners] at h
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h
    exact h.symm
  rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (arc_symmetric hj.2.2.1 hj.2.2.2 hp.2.2.1 hp.2.2.2).mp hm
  exact (arc_symmetric hj.2.2.2 hj.2.2.1 hp.2.2.2 hp.2.2.1).mp hm

theorem stitch_interval (k j : Fin (2*n)) :
    arc k (stitch A i k) j ↔ arc k (stitch A i k) (stitch A i j) := by
  rcases cases_site A i k with rfl|rfl|rfl|rfl|hk
  · have hi : Function.Involutive (stitch A i) := stitch_twice A i
    rw [stitch_left,arc_adjacent,arc_adjacent,hi.eq_iff,hi.eq_iff,stitch_left,stitch_right,or_comm]
  · rw [stitch_right]
    exact iff_of_true (arc_reverse _ _) (arc_reverse _ _)
  · rw [stitch_partners]
    exact across A i (.inl ⟨rfl,rfl⟩) j
  · rw [stitch_partners']
    exact across A i (.inr ⟨rfl,rfl⟩) j
  rw [stitch_other A i hk]
  exact untouched A i hk j

/-- Impose the bond from `prev i` to `i` and reconnect their former partners. -/
def join : Matching n where
  pair := stitch A i
  involutive := stitch_twice A i
  fixed k h := stitch_parity A i k (congrArg (fun j => j.val % 2) h)
  parity := stitch_parity A i
  interval := stitch_interval A i

@[simp] theorem join_left : (join A i).pair (prev i) = i := stitch_left A i
@[simp] theorem join_right : (join A i).pair i = prev i := stitch_right A i
@[simp] theorem join_partners : (join A i).pair (A.pair (prev i)) = A.pair i :=
  stitch_partners A i
@[simp] theorem join_partners' : (join A i).pair (A.pair i) = A.pair (prev i) :=
  stitch_partners' A i

theorem join_other {k : Fin (2*n)} (hl : k ≠ prev i) (hr : k ≠ i)
    (ha : k ≠ A.pair (prev i)) (hb : k ≠ A.pair i) :
    (join A i).pair k = A.pair k := stitch_other A i ⟨hl,hr,ha,hb⟩

theorem join_self (h : A.pair i = prev i) : join A i = A := by
  have he : A.pair (prev i) = i := ((A.pair_eq i (prev i)).mp h).symm
  apply Matching.ext
  funext k
  change stitch A i k = _
  simp [stitch,he]

@[simp] theorem join_idempotent : join (join A i) i = join A i := join_self _ _ (join_right _ _)

end Quench.Bethe.Pairings
end
