import Kpz.YangianBoundary.Cost

/-!
# Arranging rapidities along an interval

Site zero is the probe. All other sites may contain an ordinary
factor, a factor of a prescribed rapidity, or no factor. Vacant
sites allow comparison of words on a common tensor product.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic

abbrev Plan := ℕ → Option ℝ

namespace Plan

variable {a b c i j L q R : ℕ} [NeZero L] {S T : Plan} {u : ℝ}

def slot (L : ℕ) [NeZero L] (S : Plan) (i : ℕ) : Option (Letter (0 : Fin L)) :=
  if h : 0 < i ∧ i < L then
    (S i).map (fun v => ⟨⟨i,h.2⟩,by intro e; have := congrArg Fin.val e; simp at this; omega,v⟩)
  else none

def segment (L : ℕ) [NeZero L] (S : Plan) (a b : ℕ) : Word (0 : Fin L) :=
  (List.range' a (b-a)).filterMap (slot L S)

def word (L : ℕ) [NeZero L] (S : Plan) := segment L S 0 L

lemma slot_some {z : Letter (0 : Fin L)} (h : slot L S i = some z) :
    z.site.val = i ∧ S i = some z.shift := by
  unfold slot at h
  split at h
  · obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨rfl,hv⟩
  · contradiction

lemma segment_congr (L : ℕ) [NeZero L] (he : ∀ i, a ≤ i → i < b → S i = T i) :
    segment L S a b = segment L T a b := by
  refine List.filterMap_congr fun i hi => ?_
  rw [List.mem_range'_1] at hi
  rw [slot, slot, he i hi.1 (by omega)]

lemma segment_split (L : ℕ) [NeZero L] (S : Plan) (hab : a ≤ b) (hbc : b ≤ c) :
    segment L S a b ++ segment L S b c = segment L S a c := by
  rw [segment,segment,segment,← List.filterMap_append]
  have e := List.range'_append_1 (s := a) (m := b-a) (n := c-b)
  rw [show a+(b-a) = b by omega, show b-a+(c-b) = c-a by omega] at e
  rw [e]

lemma segment_empty (L : ℕ) [NeZero L] (S : Plan) (a : ℕ) : segment L S a a = [] := by
  simp [segment]

lemma segment_one (L : ℕ) [NeZero L] (S : Plan) (a : ℕ) :
    segment L S a (a+1) = (slot L S a).toList := by
  simp only [segment, Nat.add_sub_cancel_left,List.range'_one,List.filterMap_cons]
  cases slot L S a <;> rfl

lemma segment_none (L : ℕ) [NeZero L] (h : S i = none) : segment L S i (i+1) = [] := by
  rw [segment_one,slot]
  split <;> simp [h]

lemma segment_length (L : ℕ) [NeZero L] (S : Plan) (a b : ℕ) :
    (segment L S a b).length ≤ b-a := by
  exact (List.length_filterMap_le ..).trans_eq List.length_range'

lemma member {z : Letter (0 : Fin L)} (hz : z ∈ segment L S a b) :
    a ≤ z.site.val ∧ z.site.val < b ∧ S z.site.val = some z.shift := by
  obtain ⟨i,hi,hs⟩ := List.mem_filterMap.mp hz
  rw [List.mem_range'_1] at hi
  obtain ⟨hv,hu⟩ := slot_some hs
  rw [hv]
  exact ⟨hi.1,by omega,hu⟩

lemma node {i : Fin L} (hi : i ∈ nodes (segment L S a b)) :
    a ≤ i.val ∧ i.val < b := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
  exact ⟨(member hz).1,(member hz).2.1⟩

lemma distinct (L : ℕ) [NeZero L] (S : Plan) (a b : ℕ) :
    (nodes (segment L S a b)).Nodup := by
  induction b with
  | zero => simp [nodes,segment]
  | succ b ih =>
    by_cases h : b < a
    · simp [nodes,segment,Nat.sub_eq_zero_of_le (show b+1 ≤ a by omega)]
    rw [← segment_split L S (by omega : a ≤ b) (Nat.le_succ b),nodes_append,
      List.nodup_append']
    refine ⟨ih,?_,?_⟩
    · rw [segment_one]
      cases slot L S b <;> simp [nodes]
    · intro i hi hj
      have := node hi
      have := node hj
      omega

def TwoValues (S : Plan) (u : ℝ) : Prop :=
  ∀ i v, S i = some v → v = 0 ∨ v = u

lemma binary (h : TwoValues S u) (L : ℕ) [NeZero L] (a b : ℕ) :
    Binary u (segment L S a b) :=
  fun _z hz => h _ _ (member hz).2.2

/-- Each interval of q sites ending just before an occupied site,
or earlier in the word, contains an ordinary letter. Sites zero
and one are reserved for the probe and a possible insertion. -/
def Spacing (S : Plan) (q : ℕ) : Prop :=
  ∀ i, S i ≠ none → ∀ j, 2 + q ≤ j → j ≤ i →
    ∃ t, j-q ≤ t ∧ t < j ∧ S t = some 0

lemma one_ordinary (hi : 0 < i) (hi' : i < L) (h : S i = some 0) :
    ordinary (segment L S i (i+1)) = 1 := by
  rw [segment_one,slot,dite_eq_left ⟨hi,hi'⟩,h]
  simp [ordinary]

lemma some_ordinary (h : ∃ t, a ≤ t ∧ t < b ∧ S t = some 0)
    (ha : 0 < a) (hb : b ≤ L) :
    1 ≤ ordinary (segment L S a b) := by
  obtain ⟨t,ht,ht',hs⟩ := h
  rw [← segment_split L S ht ht'.le, ← segment_split L S (Nat.le_succ t) ht',
    ordinary_append,ordinary_append,one_ordinary (by omega) (by omega) hs]
  omega

lemma many (hs : Spacing S q) (hi : S i ≠ none) (hl : i ≤ L)
    (hj : j ≤ i) (hj' : 2+R*q ≤ j) :
    R ≤ ordinary (segment L S (j-R*q) j) := by
  induction R generalizing j with
  | zero => omega
  | succ R ih =>
    rw [Nat.succ_mul] at hj' ⊢
    have ha := ih (j := j-q) (by omega) (by omega)
    have hb := some_ordinary (hs i hi j (by omega) hj) (by omega) (hj.trans hl)
    rw [← segment_split L S (show j-(R*q+q) ≤ j-q by omega) (by omega : j-q ≤ j),
      ordinary_append,show j-(R*q+q) = j-q-R*q by omega]
    omega

end Plan

end Kpz.Yangian.BoundaryRow
