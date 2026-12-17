import Kpz.YangianEnergy.Motion
import Kpz.YangianEnergy.Boost

/-!
# Locality of the boost recurrence

Commuting one density with an extensive charge only uses densities
of that charge which touch the given one. This bounds the range of
the resulting flux independently of the system size.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast
open scoped Matrix.Norms.Operator ContDiff

namespace Kpz.Yangian

namespace Periodic

variable {d L r : ℕ} [NeZero L] {i j k : Fin L} {A B : Fin L → ChainOp d L}

lemma Apart.split (h : Apart (2*r) i j) (k : Fin L) : Apart r i k ∨ Apart r j k := by
  by_contra! he
  unfold Apart at he
  push Not at he
  obtain ⟨⟨a, b, ha, hb, he⟩, c, e, hc, hd, hf⟩ := he
  apply h (show a+e ≤ 2*r by omega) (show c+b ≤ 2*r by omega)
  rw [Nat.cast_add, Nat.cast_add, ← add_assoc, ← add_assoc, he, hf]
  abel

lemma Local.band {m n : ℕ} (ha : ∀ i, Local i m (A i)) (hb : ∀ i, Local i n (B i))
    (hm : m ≤ r+1) (hn : n ≤ r+1) : Band A B r := by
  intro i j hij
  apply hb
  intro k hk X
  apply Commute.symm
  refine (ha i).away ?_ X
  intro hki
  obtain ⟨x, hx⟩ := mem_segment.mp hki
  obtain ⟨y, hy⟩ := mem_segment.mp hk
  exact hij (show x.val ≤ r by omega) (show y.val ≤ r by omega) (hx.trans hy.symm)

lemma Band.sum_ad (hab : Band A B r) (hbb : Band B B r) :
    Band A (fun i => adM (B i) (∑ j, B j)) (2*r) := by
  intro i j hij
  dsimp only
  rw [map_sum]
  refine Commute.sum_right _ _ _ fun k _ => ?_
  rcases hij.split k with hk|hk
  · exact commute_ad (hab (hij.mono (by omega))).eq (hab hk).eq
  · rw [ad_eq_zero (hbb hk).eq]
    exact Commute.zero_right _

lemma Band.logFlux {F : Fin L → ℝ → ChainOp d L}
    (haf : ∀ t, Band A (fun i => F i t) r)
    (hff : ∀ t, Band (fun i => F i t) (fun i => F i t) r)
    (hs : ∀ i, Smooth (F i)) (u : ℝ) :
    Band A (fun i => Periodic.logFlux (F i) (fun t => ∑ j, F j t) u) (2*r) := by
  intro i j hij
  have hc : Commute (A i) (deriv (F j) u) := by
    have he := commute_iterated (hs j) (fun t => haf t (hij.mono (by omega))) 1 u
    rw [iteratedDeriv_one] at he
    exact he
  exact hc.add_right ((haf u).sum_ad (hff u) hij)

lemma local_link (hL : 4 ≤ L) (h : Two d) (i : Fin L) : Local i 2 (link hL h i) := by
  intro X hx
  apply commute_pair
  · exact hx i (by simp [segment_end])
  · exact hx (i+1) (by simp [segment_end])

end Periodic

namespace RationalSquare

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)

variable [NeZero L]

theorem motion_range (hL : 4 ≤ L) (h : Two d) (n : ℕ) :
    Band (link hL h) (Q.motion n) (2*(n+2)) := by
  intro i j hij
  have hb (t : ℝ) : Band (link hL h) (fun k => Q.density k (n+1) t) (n+2) :=
    Local.band (local_link hL h) (fun k => Q.local_density k _ t) (by omega) le_rfl
  have hd (t : ℝ) : Band (fun k : Fin L => Q.density k (n+1) t) (fun k => Q.density k (n+1) t)
      (n+2) :=
    Local.band (fun k => Q.local_density k _ t) (fun k => Q.local_density k _ t) le_rfl le_rfl
  have hs := smooth_logFlux (Q.smooth_density j (n+1)) (Q.smooth_generator (L := L) (n+1))
  have he := commute_iterated hs (fun t =>
    Band.logFlux (F := fun k => Q.density k (n+1)) hb hd (fun k => Q.smooth_density k _)
      t hij) n 0
  exact he.neg_right

variable [NeZero d]

theorem hierarchy_boost (hL : 4 ≤ L) {n : ℕ} (hn : n+3 ≤ L) :
    Boost (link hL Q.h8) (Q.chargeAt L n) (Q.motion n) (2*(n+2)) where
  motion := Q.motion_identity hL hn
  band := Q.motion_range hL _ n

end RationalSquare

end Kpz.Yangian
