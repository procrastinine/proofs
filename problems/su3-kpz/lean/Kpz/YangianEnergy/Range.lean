import Kpz.YangianEnergy.Ring

/-!
# Finite ranges on a periodic chain

Two sites are separated at radius r when their forward intervals
of length r+1 are disjoint. This symmetric definition makes both
directions of a single shift available, even across the periodic
boundary.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Fin.NatCast

namespace Kpz.Yangian.Periodic

variable {L : ℕ} [NeZero L] {ι : Type*} [Fintype ι]
  {i j : Fin L} {r s : ℕ}

def Apart (r : ℕ) (i j : Fin L) : Prop :=
  ∀ ⦃a b : ℕ⦄, a ≤ r → b ≤ r → i + (a : Fin L) ≠ j + (b : Fin L)

namespace Apart

lemma symm (h : Apart r i j) : Apart r j i := fun _ _ ha hb => (h hb ha).symm

lemma mono (h : Apart s i j) (hrs : r ≤ s) : Apart r i j :=
  fun _ _ ha hb => h (ha.trans hrs) (hb.trans hrs)

lemma base (h : Apart (r+1) i j) : Apart r i j := h.mono (by omega)

lemma ne (h : Apart r i j) : i ≠ j := by
  simpa using h (Nat.zero_le r) (Nat.zero_le r)

lemma next (h : Apart (r+1) i j) : Apart r (i+1) j := by
  intro a b ha hb he
  apply h (show 1+a ≤ r+1 by omega) (show b ≤ r+1 by omega)
  rwa [Nat.cast_add, Nat.cast_one, ← add_assoc]

lemma prev (h : Apart (r+1) i j) : Apart r (i-1) j := by
  intro a b ha hb he
  apply h (show a ≤ r+1 by omega) (show b+1 ≤ r+1 by omega)
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← he]
  abel

lemma far (i : Fin L) (hl : 2*r+1 < L) : ∃ j, Apart r i j := by
  refine ⟨i + ((r+1 : ℕ) : Fin L), ?_⟩
  intro a b ha hb he
  rw [add_assoc, ← Nat.cast_add] at he
  have hh := congrArg Fin.val (add_left_cancel he)
  rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hh
  omega

end Apart

/-- Locality with respect to a generating collection of densities. -/
def Band (A D : Fin L → Mat ι) (r : ℕ) : Prop :=
  ∀ ⦃i j⦄, Apart r i j → Commute (A i) (D j)

namespace Band

variable {A D E : Fin L → Mat ι}

lemma mono (h : Band A D r) (hrs : r ≤ s) : Band A D s :=
  fun _ _ he => h (he.mono hrs)

lemma widen (h : Band A D r) : Band A D (r+1) := h.mono (by omega)

lemma next (h : Band A D r) : Band A (fun j => D (j+1)) (r+1) :=
  fun _ _ he => h he.symm.next.symm

lemma prev (h : Band A D r) : Band A (fun j => D (j-1)) (r+1) :=
  fun _ _ he => h he.symm.prev.symm

lemma add (h : Band A D r) (he : Band A E r) : Band A (fun j => D j + E j) r :=
  fun _ _ hx => (h hx).add_right (he hx)

lemma sub (h : Band A D r) (he : Band A E r) : Band A (fun j => D j - E j) r :=
  fun _ _ hx => (h hx).sub_right (he hx)

variable [DecidableEq ι]

lemma ad (h : Band A D r) (he : Band A E r) : Band A (fun j => adM (D j) (E j)) r :=
  fun _ _ hx => commute_ad (h hx).eq (he hx).eq

lemma bracket (h : Band A D r) : Band A (Periodic.bracket D) (r+1) := h.prev.ad h.widen

lemma smul (h : Band A D r) (c : ℂ) : Band A (fun j => c • D j) r :=
  fun _ _ hx => (h hx).smul_right _

omit [DecidableEq ι] in
lemma constant_commutes (h : Band A D r) (hl : 2*r + 1 < L) (he : ∀ i, D i = D (i+1)) :
    ∀ i j, Commute (A i) (D j) := by
  have hall (i : Fin L) (n : ℕ) : D i = D (i + (n : Fin L)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact ih.trans (he _)
  have hc (i : Fin L) : D 0 = D i := by simpa using hall 0 i.val
  intro i j
  obtain ⟨k, hk⟩ := Apart.far i hl
  rw [← hc j, hc k]
  exact h hk

end Band

theorem link_band {d : ℕ} (hL : 4 ≤ L) (h Y : Two d) :
    Band (link hL h) (link hL Y) 1 := by
  intro i j hij
  exact pair_disjoint _ _ hij.ne hij.symm.next.ne.symm hij.next.ne
    (fun h => hij.ne (add_right_cancel h)) h Y

end Kpz.Yangian.Periodic
