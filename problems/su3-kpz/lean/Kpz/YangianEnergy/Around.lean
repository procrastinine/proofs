import Kpz.YangianEnergy.CurrentTerm
import Kpz.ThermalState.Support

/-!
# Support around a cut of a ring

The current of a finite-range interaction acts near its cut. A
commutator with another finite-range interaction only enlarges this
radius by a constant. In particular a traceless observable supported
both at the cut and at a distant seam must be zero.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy

namespace Periodic

variable {d L r s : ℕ} [NeZero L] {i j k : Fin L} {X Y : ChainOp d L}

lemma Apart.cover (h : Apart (r+s) i j) (k : Fin L) : Apart r k i ∨ Apart s k j := by
  classical
  by_contra! he
  unfold Apart at he
  push Not at he
  obtain ⟨⟨a,b,ha,hb,h₁⟩,c,e,hc,he,h₂⟩ := he
  apply h (show b+c ≤ r+s by omega) (show e+a ≤ r+s by omega)
  rw [Nat.cast_add, Nat.cast_add, ← add_assoc, ← add_assoc, ← h₁, ← h₂]
  abel

lemma Apart.of_interval (hi : r < i.val) (hj : i.val + r < L) : Apart r i 0 := by
  intro a b ha hb he
  have hv := congrArg Fin.val he
  rw [zero_add, Fin.val_add, Fin.val_natCast, Fin.val_natCast,
    Nat.mod_eq_of_lt (by omega : a<L), Nat.mod_eq_of_lt (by omega : b<L),
    Nat.mod_eq_of_lt (by omega : i.val + a < L)] at hv
  omega

/-- The support is inside the ring neighbourhood of radius r about i. -/
def Around (i : Fin L) (r : ℕ) (X : ChainOp d L) : Prop :=
  ∀ k, Apart r k i → ∀ Z : One d, Commute (loc k Z) X

lemma same_segment_not_apart (hi : i ∈ segment k r) (hj : j ∈ segment k r) :
    ¬ Apart r i j := by
  obtain ⟨a,rfl⟩ := mem_segment.mp hi
  obtain ⟨b,rfl⟩ := mem_segment.mp hj
  exact fun h => h b.isLt.le a.isLt.le (by abel)

namespace Around

lemma enlarge (h : Around i r X) (hs : r ≤ s) : Around i s X :=
  fun k hk => h k (hk.mono hs)

lemma avoid (h : Around i r X) : Avoid (fun k => Apart r k i) X :=
  fun k hk a b => (h k hk (eu a b)).symm.eq

lemma add (h : Around i r X) (g : Around i r Y) : Around i r (X+Y) :=
  fun k hk Z => (h k hk Z).add_right (g k hk Z)

lemma sub (h : Around i r X) (g : Around i r Y) : Around i r (X-Y) :=
  fun k hk Z => (h k hk Z).sub_right (g k hk Z)

lemma smul (h : Around i r X) (z : ℂ) : Around i r (z • X) :=
  fun k hk Z => (h k hk Z).smul_right z

lemma next (h : Around (i-1) r X) : Around i (r+1) X :=
  fun k hk => h k hk.symm.prev.symm

lemma sum {α : Type*} {A : α → ChainOp d L} {E : Finset α}
    (h : ∀ a ∈ E, Around i r (A a)) : Around i r (∑ a ∈ E, A a) :=
  fun k hk Z => Commute.sum_right E A _ fun a ha => h a ha k hk Z

lemma zero [NeZero d] (h : Around i r X) (g : Around j s X) (he : Apart (r+s) i j)
    (ht : trace X = 0) : X = 0 := by
  have hx : ∀ k, (siteMU k).Comm X := by
    intro k
    rcases he.cover k with hk|hk
    · exact h.avoid k hk
    · exact g.avoid k hk
  rw [scalar_of_avoid hx]
  simp [ntr,ht]

lemma local_ad (h : Around i r X) (hl : Local j s Y) :
    Around i (r+s) (adM Y X) := by
  intro k hk Z
  by_cases he : k ∈ segment j s
  · have hc : Commute X Y := by
      refine hl X fun l hl A => (h l ?_ A).symm
      exact (hk.symm.cover l).resolve_right (same_segment_not_apart hl he)
    rw [ad_eq_zero hc.symm.eq]
    exact Commute.zero_right _
  exact commute_ad (hl.away he Z).eq (h k (hk.mono (by omega)) Z).eq

lemma sum_ad (h : Around i r X) {A : Fin L → ChainOp d L} (ha : ∀ j, Local j s (A j)) :
    Around i (r+s) (adM (∑ j, A j) X) := by
  have hx : adM (∑ j, A j) X = ∑ j, adM (A j) X := by
    rw [ad_skew, map_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => (ad_skew _ _).symm
  rw [hx]
  exact Around.sum fun j _ => h.local_ad (ha j)

lemma arc_ad (h : Around i r X) (a b : Fin L) (q : One d) :
    Around i (r+1) (adM X (arcSpin a b q)) := by
  rw [arcSpin, map_sum]
  apply Around.sum
  intro j _
  have hl : Local j 1 (loc j q) := fun K hk => hk j (by simp [segment_end]) q
  rw [ad_skew, ← neg_one_smul ℂ]
  exact (h.local_ad hl).smul _

end Around

lemma cut_around {A : Fin L → ChainOp d L} {q : One d}
    (hl : ∀ i, Local i r (A i)) (hc : ∀ i, Commute (A i) (charge q)) (j : Fin L) :
    Around j r (cutCurrent A q j) := by
  apply Around.sum
  intro i _ k hk Z
  by_cases h : r ≤ (j-i).val+1
  · rw [contribution_vanish (hl i) (hc i) h]
    exact Commute.zero_right _
  apply (contribution_local (hl i) (hc i) j).away _ Z
  intro hki
  have hji : j ∈ segment i r := mem_segment.mpr ⟨⟨(j-i).val, by omega⟩, by simp⟩
  exact same_segment_not_apart hki hji hk

omit [NeZero L] in
lemma trace_cut (A : Fin L → ChainOp d L) (q : One d) (j : Fin L) :
    trace (cutCurrent A q j) = 0 := by
  rw [cutCurrent, trace_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [contribution, trace_smul, ad_apply, trace_sub, trace_mul_comm, sub_self, smul_zero]

end Periodic
end Kpz.Yangian
