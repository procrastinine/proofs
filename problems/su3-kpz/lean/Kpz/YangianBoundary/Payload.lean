import Kpz.YangianBoundary.Labels
import Kpz.YangianBoundary.Front

/-!
# A canonical cell for each list of rapidities

Site one is left vacant for a possible insertion. Larger volumes
give the same pressure by the comparison of labelled words.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic

namespace Plan

variable {L a b : ℕ} [NeZero L] {S : Plan} {l k : List ℝ} {u : ℝ}

def payload (l : List ℝ) : Plan := fun i => if i < 2 then none else l[i-2]?

lemma payload_values (h : ∀ v ∈ l, v = 0 ∨ v = u) : TwoValues (payload l) u := by
  intro i v hv
  unfold payload at hv
  split at hv
  · contradiction
  obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp hv
  exact h _ (List.getElem_mem ..)

lemma clear (h : ∀ i, a ≤ i → i < b → S i = none) :
    segment L S a b = [] := by
  by_contra hn
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨ha,hb,he⟩ := member hz
  rw [h _ ha hb] at he
  contradiction

lemma segment_values (h : 0 < a) (hb : a+l.length ≤ L)
    (he : ∀ i, a ≤ i → i < a+l.length → S i = l[i-a]?) :
    (segment L S a (a+l.length)).map Letter.shift = l := by
  let g : ℕ → ℝ := fun i => (S i).getD 0
  have e : (List.range' a l.length).map g = l := by
    refine List.ext_getElem (by simp) fun i hi hj => ?_
    rw [List.getElem_map,List.getElem_range',one_mul]
    unfold g
    rw [he _ (by omega) (by omega),Nat.add_sub_cancel_left,List.getElem?_eq_getElem hj]
    rfl
  rw [segment,Nat.add_sub_cancel_left,List.map_filterMap]
  refine (List.filterMap_eq_map_iff_forall_eq_some.mpr ?_).trans e
  intro i hi
  rw [List.mem_range'_1] at hi
  unfold g
  rw [slot,dite_eq_left (by omega : 0 < i ∧ i < L),he i hi.1 hi.2,
    List.getElem?_eq_getElem (by omega : i-a < l.length)]
  rfl

lemma letters (hL : 2+l.length ≤ L) (h : ∀ i, 2 ≤ i → S i = l[i-2]?) :
    (segment L S 2 L).map Letter.shift = l := by
  rw [← segment_split L S (by omega : 2 ≤ 2+l.length) hL,
    clear (L := L) (S := S) (a := 2+l.length) (b := L)
      (fun i hi _ => (h i (by omega)).trans (List.getElem?_eq_none_iff.mpr (by omega))),
    List.append_nil]
  exact segment_values (by omega) hL (fun i hi _ => h i hi)

lemma payload_word (hL : 2+l.length ≤ L) :
    (word L (payload l)).map Letter.shift = l := by
  rw [word,← segment_split L (payload l) (Nat.zero_le 2) (by omega : 2 ≤ L),
    clear (L := L) (a := 0) (b := 2) (S := payload l)
      (fun i _ hi => by simp [payload,hi]),List.nil_append]
  exact letters hL (fun i hi => by simp [payload,show ¬i < 2 by omega])

lemma front_word (u : ℝ) (hL : 2+l.length ≤ L) :
    (word L (front (payload l) u)).map Letter.shift = u::l := by
  let S := front (payload l) u
  have he := letters (S := S) hL (fun i hi => by
    rw [show S i = payload l i from Function.update_of_ne (by omega : i ≠ 1) ..]
    simp [payload,show ¬i < 2 by omega])
  have hs : (segment L S 0 2).map Letter.shift = [u] := by
    rw [← segment_split L S (Nat.zero_le 1) (by omega : 1 ≤ 2),segment_one,segment_one]
    simp [slot,S,front,show 1 < L by omega]
  rw [word,← segment_split L S (Nat.zero_le 2) (by omega : 2 ≤ L),List.map_append,he,hs]
  rfl

lemma word_distinct (L : ℕ) [NeZero L] (S : Plan) : (nodes (word L S)).Nodup := distinct ..

end Plan

variable {N d L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ) {p : Fin L}

open Plan

def cell (l : List ℝ) := system Q v μ (word (l.length+2) (payload l))

lemma value {l : List ℝ} {w : Word p} (hd : (nodes w).Nodup)
    (h : (w.map Letter.shift).Perm l) (x : Flows) :
    (system Q v μ w).value x = (cell Q v μ l).value x := by
  refine rapidities Q v μ hd (word_distinct ..) ?_ x
  rwa [payload_word (by omega)]

lemma value_perm {l k : List ℝ} (h : l.Perm k) (x : Flows) :
    (cell Q v μ l).value x = (cell Q v μ k).value x :=
  value Q v μ (word_distinct ..) (by rwa [payload_word (by omega)]) x

lemma insertion_value [NeZero L] (u : ℝ) {l : List ℝ} (h : 2+l.length ≤ L) (x : Flows) :
    insertion Q v μ u L (payload l) x =
      (cell Q v μ (u::l)).value x - (cell Q v μ l).value x := by
  rw [Plan.insertion,price,price,
    value Q v μ (word_distinct ..) (List.Perm.of_eq (front_word u h)),
    value Q v μ (word_distinct ..) (List.Perm.of_eq (payload_word h))]

end Kpz.Yangian.BoundaryRow
