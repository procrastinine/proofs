import Kpz.YangianBoundary.TwistPair

/-!
# Coupling a distinguished spin to an ordered interval

The level-one sum for a list is recursive. Its first term couples
the initial site to each of the remaining sites. The fundamental
commutation used below is the covariance of this term when the two
sites in a gate have a common spectator.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {p i j : Fin L}
    (Q : RationalSquare V) (t : ℝ) (b : Fin N)

def links (V : Rep G (Fin d)) (b : Fin N) (i : Fin L) : List (Fin L) → ChainOp d L
  | [] => 0
  | j::l => wedge V b i j + links V b i l

def triangle (V : Rep G (Fin d)) (b : Fin N) : List (Fin L) → ChainOp d L
  | [] => 0
  | j::l => links V b j l + triangle V b l

lemma links_free {M : ChainOp d L} {l : List (Fin L)}
    (hi : ∀ a, Commute M (loc i (V.T a)))
    (hl : ∀ j ∈ l, ∀ a, Commute M (loc j (V.T a))) :
    Commute M (links V b i l) := by
  induction l with
  | nil => exact Commute.zero_right _
  | cons j l ih =>
    rw [links]
    exact (wedge_away b hi (hl j List.mem_cons_self)).add_right (ih fun k hk => hl k (by simp [hk]))

lemma triangle_free {M : ChainOp d L} {l : List (Fin L)}
    (hl : ∀ j ∈ l, ∀ a, Commute M (loc j (V.T a))) :
    Commute M (triangle V b l) := by
  induction l with
  | nil => exact Commute.zero_right _
  | cons j l ih =>
    have hs : ∀ k ∈ l, ∀ a, Commute M (loc k (V.T a)) := fun k hk => hl k (by simp [hk])
    rw [triangle]
    exact (links_free b (hl j List.mem_cons_self) hs).add_right (ih hs)

lemma not_probe (l : Word p) : p ∉ nodes l := by
  intro h
  obtain ⟨a,_,ha⟩ := List.mem_map.mp h
  exact a.fresh ha.symm

lemma gate_links (a : Letter p) {l : List (Fin L)} (hp : p ∉ l) (hi : a.site ∉ l) :
    Commute (gate Q a t) (links V b p l + links V b a.site l) := by
  induction l with
  | nil => rw [links,links,add_zero]; exact Commute.zero_right _
  | cons j l ih =>
    rw [List.mem_cons,not_or] at hp hi
    rw [links,links,add_add_add_comm]
    exact (gate_wedge Q t b a (Ne.symm hp.1) (Ne.symm hi.1)).add_right (ih hp.2 hi.2)

lemma gate_spectator (a : Letter p) {l : List (Fin L)} (hp : p ∉ l) (hi : a.site ∉ l) :
    Commute (gate Q a t) (triangle V b l) :=
  triangle_free b fun _j hj c => gate_free Q t c a (fun e => hp (e ▸ hj)) (fun e => hi (e ▸ hj))

lemma row_links (l : Word p) (hd : (nodes l).Nodup) (hp : i ≠ p) (hi : i ∉ nodes l) :
    Commute (row Q l t) (wedge V b p i - links V b i (nodes l)) := by
  induction l with
  | nil => rw [row_nil]; exact Commute.one_left _
  | cons a l ih =>
    change (a.site :: nodes l).Nodup at hd
    rw [List.nodup_cons] at hd
    change i ∉ a.site :: nodes l at hi
    rw [List.mem_cons,not_or] at hi
    rw [row_cons]
    change Commute _ (wedge V b p i - links V b i (a.site :: nodes l))
    rw [links]
    refine Commute.mul_left ?_ ?_
    · have he := gate_wedge Q t b a hp hi.1
      rw [wedge_neg b (Ne.symm hi.1),← sub_eq_add_neg] at he
      rw [← sub_sub]
      exact he.sub_right (links_free b (fun c => gate_free Q t c a hp hi.1)
        (fun j hj c => gate_free Q t c a (fun e => not_probe l (e ▸ hj))
          (fun e => hd.1 (e ▸ hj))))
    · rw [add_comm,← sub_sub]
      apply (ih hd.2 hi.2).sub_right
      exact wedge_away b (fun c => (away_site Q hp hi.2 _ t).symm)
        (fun c => (away_site Q a.fresh.symm hd.1 _ t).symm)

end Kpz.Yangian.BoundaryRow
