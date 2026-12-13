module

public import Mbl.Heisenberg.Trees.Prune

/-!
# The half-length estimate

At a vertex we count its interval once, and count every private point
a second time. When the tree branches, a point private at the parent is
either private at one child or counted in at least two child intervals.
Only extensions at inverses need an extra charge. At the root all points
are private, and at a stop none are, giving the factor of two.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Tree

open Finset

variable {b : Grid} {I J : Span} {T : Tree b} {A S D E : Finset ℤ}

def tally (a : ℕ) (f : Span → ℕ) : Tree b → ℕ
  | leaf .. => a
  | stop J .. => f J
  | comm X Y _ | inv1 X Y .. => tally a f X + tally a f Y
  | inv0 X .. => tally a f X
  | inv2 X Y Z .. => tally a f X + tally a f Y + tally a f Z

def free (T : Tree b) := tally 1 (fun _ => 0) T
def stops (T : Tree b) := tally 0 (fun _ => 1) T
def stopLength (T : Tree b) := tally 0 Span.len T

lemma weight_eq (T : Tree b) : T.weight = T.free + T.stopLength := by
  unfold free stopLength
  induction T <;> simp only [tally,weight] <;> omega

lemma bottom_pos (T : Tree b) : 1 ≤ T.free + T.stops := by
  unfold free stops
  induction T <;> simp only [tally] <;> omega

theorem Coded.free_or_two (h : T.Coded) (hv : Visible ∅ T) : 1 ≤ T.free ∨ 2 ≤ T.stops := by
  induction h with
  | leaf => exact .inl le_rfl
  | stop hj =>
    have hh := card_le_card hv
    rw [Span.cells_card,card_empty] at hh
    have := hj.len_pos
    omega
  | @comm X Y _ _ _ _ _ _ _ _ _ _ | @inv1 X Y _ _ _ _ _ _ _ _ _ _ _ =>
    have hx := X.bottom_pos
    have hy := Y.bottom_pos
    simp only [free,stops,tally] at *
    omega
  | inv0 _ _ _ ihx => exact ihx hv.2
  | @inv2 X Y Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have hx := X.bottom_pos
    have hy := Y.bottom_pos
    simp only [free,stops,tally] at *
    omega

def share (A S : Finset ℤ) := S.card + (S \ A).card

lemma share_le (A S : Finset ℤ) : share A S ≤ 2*S.card := by
  have := card_le_card (sdiff_subset : S \ A ⊆ S)
  unfold share
  omega

lemma share_mono (h : S ⊆ D) (A : Finset ℤ) : share A S ≤ share A D :=
  Nat.add_le_add (card_le_card h) (card_le_card (sdiff_subset_sdiff h (Subset.refl _)))

lemma share_smaller (h : S ⊆ D) (E : Finset ℤ) : share D E ≤ share S E :=
  Nat.add_le_add_left (card_le_card (sdiff_subset_sdiff (Subset.refl _) h)) _

lemma share_split (A S D : Finset ℤ) :
    share A (S ∪ D) ≤ share (A ∪ D) S + share (A ∪ S) D := by
  have hs : (S ∪ D) \ A ⊆ (S \ (A ∪ D)) ∪ (D \ (A ∪ S)) ∪ (S ∩ D) := by
    intro i
    simp only [mem_sdiff,mem_union,mem_inter]
    tauto
  have hc := ((card_le_card hs).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _)
  have h := card_union_add_card_inter S D
  unfold share
  omega

lemma share_three (A S D E : Finset ℤ) :
    share A (S ∪ D ∪ E) ≤
      share (A ∪ D ∪ E) S + share (A ∪ S ∪ E) D + share (A ∪ S ∪ D) E := by
  have h := share_split (A ∪ E) S D
  rw [union_assoc A E D,union_comm E D,← union_assoc,union_assoc A E S,
    union_comm E S,← union_assoc] at h
  have h' := share_split A (S ∪ D) E
  rw [← union_assoc A S D] at h'
  exact h'.trans (Nat.add_le_add_right h _)

lemma share_extend (h : I.Valid b) (hin : I.cells ⊆ S)
    (hj : J.cells ⊆ (I.base b).cells ∪ S) (A : Finset ℤ) :
    share A J.cells ≤ share A S + 8*R := by
  have hsub : J.cells ⊆ S ∪ ((I.base b).cells \ I.cells) := by
    intro i hi
    by_cases hp : i ∈ I.cells
    · exact mem_union_left _ (hin hp)
    rcases mem_union.mp (hj hi) with hi | hi
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hi,hp⟩)
    · exact mem_union_left _ hi
  apply (share_mono hsub A).trans
  apply (share_split _ _ _).trans
  apply Nat.add_le_add (share_smaller subset_union_left _)
  apply (share_le _ _).trans
  have hs := card_sdiff_add_card_eq_card (h.within_expand (2*R)).cells_subset
  change ((I.base b).cells \ I.cells).card + I.cells.card = (I.base b).cells.card at hs
  rw [Span.cells_card,Span.cells_card] at hs
  have := Span.base_length b I
  omega

lemma Coded.half_aux (h : T.Coded) (hv : Visible A T) :
    share A T.span.cells + (if T.isInv then 0 else 8*R) ≤
      T.stopLength + 242*(T.free+T.stops) := by
  induction h generalizing A with
  | @leaf k δ hk =>
    have hl : (Span.initial b k).len ≤ 41 := by
      simp only [Span.initial,Span.len,Span.expand,R]
      omega
    have hs := share_le A (Span.initial b k).cells
    rw [Span.cells_card] at hs
    simp [Tree.span,isInv,R,free,stops,stopLength,tally]
    omega
  | @stop J P δ m hj =>
    change J.cells ⊆ A at hv
    cases m <;> simp [Tree.span,isInv,R,free,stops,stopLength,tally,share,
      sdiff_eq_empty_iff_subset.mpr hv]
  | @comm X Y o hx hy hi hr hm hl ho ihx ihy =>
    specialize ihx hv.2.2.1
    specialize ihy hv.2.2.2
    have hs := share_split A X.span.cells Y.span.cells
    simp [hi,hr,R,free,stops,stopLength] at ihx ihy
    simp [Tree.span,isInv,hm.cells,R,free,stops,stopLength,tally]
    omega
  | @inv0 X J l r hx hm hj ihx =>
    specialize ihx hv.2
    have hs := share_extend (J := J) hx.span (Subset.refl _) (by rw [hj]; exact subset_union_left) A
    simp [hm.regular,R,free,stops,stopLength] at ihx
    simp [Tree.span,isInv,free,stops,stopLength,tally]
    unfold R at hs
    omega
  | @inv1 X Y J l r t hx hm hy ha hj ihx ihy =>
    specialize ihx hv.2.1
    specialize ihy hv.2.2
    have he := share_extend (J := J) hx.span
      (subset_union_left : X.span.cells ⊆ X.span.cells ∪ Y.span.cells)
      (hj.trans (union_subset_union (Subset.refl _) subset_union_right)) A
    have hs := share_split A X.span.cells Y.span.cells
    simp [hm.regular,ha.regular,R,free,stops,stopLength] at ihx ihy
    simp [Tree.span,isInv,free,stops,stopLength,tally]
    unfold R at he
    omega
  | @inv2 X Y Z J l r t u hx hm hy ha hz ha' hj ihx ihy ihz =>
    specialize ihx hv.2.1
    specialize ihy hv.2.2.1
    specialize ihz hv.2.2.2
    rw [union_assoc] at hj
    have he := share_extend (J := J) hx.span
      (S := X.span.cells ∪ Y.span.cells ∪ Z.span.cells)
      (subset_union_left.trans subset_union_left)
      (hj.trans (union_subset_union (Subset.refl _) (by rw [union_assoc]; exact subset_union_right))) A
    have hs := share_three A X.span.cells Y.span.cells Z.span.cells
    simp [hm.regular,ha.regular,ha'.regular,R,free,stops,stopLength] at ihx ihy ihz
    simp only [← union_assoc] at ihx ihy ihz
    simp [Tree.span,isInv,free,stops,stopLength,tally]
    unfold R at he
    omega

theorem Coded.half (h : T.Coded) (hv : Visible ∅ T) :
    2*T.span.len ≤ T.stopLength + 242*(T.free+T.stops) := by
  have := h.half_aux hv
  simp only [share,sdiff_empty,Span.cells_card] at this
  omega

end Mbl.Heisenberg.Rotation.Tree
