module

public import Mbl.Heisenberg.Trees.Tests

/-!
# Stopping where no private cell remains

On the descent from the root, A is the union of the intervals of
incomparable branches already passed. At a split we add each sibling's
interval to A. We stop exactly when the entire interval is covered by A.
The strings of surviving marks are unchanged, because a stop retains the
shift of its subtree.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Tree

open Finset

variable {b : Grid} {X Y Z T : Tree b} {J : Span} {A B : Finset ℤ} {l r : Bool}

def Private (A : Finset ℤ) (I : Span) := ∃ i ∈ I.cells, i ∉ A

lemma private_iff {I : Span} : Private A I ↔ ¬ I.cells ⊆ A :=
  not_subset.symm

def stopped : Tree b → Bool
  | stop .. => true
  | _ => false

def Visible (A : Finset ℤ) : Tree b → Prop
  | stop J .. => J.cells ⊆ A
  | leaf k _ => Private A (Span.initial b k)
  | comm X Y _ => Private A (X.span.join Y.span) ∧ X.Contact Y ∧
    Visible (A ∪ Y.span.cells) X ∧ Visible (A ∪ X.span.cells) Y
  | inv0 X J .. => Private A J ∧ Visible A X
  | inv1 X Y J .. => Private A J ∧
    Visible (A ∪ Y.span.cells) X ∧ Visible (A ∪ X.span.cells) Y
  | inv2 X Y Z J .. => Private A J ∧
    Visible (A ∪ Y.span.cells ∪ Z.span.cells) X ∧
    Visible (A ∪ X.span.cells ∪ Z.span.cells) Y ∧
    Visible (A ∪ X.span.cells ∪ Y.span.cells) Z

lemma Visible.private_iff (h : Visible A T) : Private A T.span ↔ T.stopped = false := by
  cases T <;> simp only [Visible] at h <;>
    simp only [span,stopped,Bool.true_eq_false,iff_false,iff_true]
  · exact h
  · exact h.1
  · exact h.1
  · exact h.1
  · exact h.1
  · exact fun hv => Tree.private_iff.mp hv h

def freeze (T : Tree b) := stop T.span T.shift T.principal T.isInv

def prune (A : Finset ℤ) : Tree b → Tree b
  | leaf k δ => if (Span.initial b k).cells ⊆ A then (leaf k δ).freeze else leaf k δ
  | comm X Y o => if (X.span.join Y.span).cells ⊆ A then (comm X Y o).freeze else
      comm (prune (A ∪ Y.span.cells) X) (prune (A ∪ X.span.cells) Y) o
  | inv0 X J l r => if J.cells ⊆ A then (inv0 X J l r).freeze else
      inv0 (prune A X) J l r
  | inv1 X Y J l r t => if J.cells ⊆ A then (inv1 X Y J l r t).freeze else
      inv1 (prune (A ∪ Y.span.cells) X) (prune (A ∪ X.span.cells) Y) J l r t
  | inv2 X Y Z J l r t u => if J.cells ⊆ A then (inv2 X Y Z J l r t u).freeze else
      inv2 (prune (A ∪ Y.span.cells ∪ Z.span.cells) X)
        (prune (A ∪ X.span.cells ∪ Z.span.cells) Y)
        (prune (A ∪ X.span.cells ∪ Y.span.cells) Z) J l r t u
  | stop J δ P m => stop J δ P m

@[simp] lemma prune_span (A : Finset ℤ) (T : Tree b) : (prune A T).span = T.span := by
  induction T generalizing A <;> rw [prune]
  all_goals split <;> simp_all only [freeze,span]

@[simp] lemma prune_shift (A : Finset ℤ) (T : Tree b) : (prune A T).shift = T.shift := by
  induction T generalizing A <;> rw [prune]
  all_goals split <;> simp_all only [freeze,shift]

@[simp] lemma prune_inv (A : Finset ℤ) (T : Tree b) : (prune A T).isInv = T.isInv := by
  cases T <;> rw [prune]
  all_goals split <;> rfl

@[simp] lemma prune_principal (A : Finset ℤ) (T : Tree b) : (prune A T).principal = T.principal := by
  cases T <;> rw [prune]
  all_goals split <;> simp only [freeze,principal,prune_span,span]

lemma prune_step (A : Finset ℤ) (T : Tree b) :
    (prune A T).step = T.step ∨ (prune A T).step.len = 0 := by
  cases T <;> rw [prune]
  all_goals first | exact .inl rfl | split <;> first | exact .inr rfl | exact .inl (prune_principal _ _)

@[simp] lemma prune_endpoint (A : Finset ℤ) (T : Tree b) (s : Config b.volume) (o : Bool) :
    (prune A T).endpoint s o = T.endpoint s o := by simp [endpoint]

@[simp] lemma prune_key (A : Finset ℤ) (T : Tree b) (J : Span) (l r : Bool) (s : Config b.volume) :
    (prune A T).key J l r s = T.key J l r s := by simp [key]

lemma Main.prune (h : X.Main J l r) (A : Finset ℤ) : (Tree.prune A X).Main J l r := by
  refine ⟨by simpa using h.regular,by simpa using h.change,?_,
    by simpa using h.inside,by simpa using h.outside⟩
  rw [prune_span]
  rcases prune_step A X with he | he
  · rw [he]
    exact h.earlier
  · rw [he]
    exact lt_of_le_of_lt (Nat.zero_le _) h.earlier

lemma Aux.prune (h : Y.Aux X J) (A B : Finset ℤ) :
    (Tree.prune B Y).Aux (Tree.prune A X) J := by
  exact ⟨by simpa using h.regular,by simpa using h.diagonal,by simpa using h.shorter,
    by simpa using h.inside,by simpa using h.meets⟩

lemma Valid.freeze (h : T.Valid) : T.freeze.Coded :=
  .stop h.span h.supported h.principal_valid h.principal h.coded.small

lemma Valid.prune (h : T.Valid) (A : Finset ℤ) : (Tree.prune A T).Coded := by
  induction h generalizing A with
  | leaf hk hδ =>
    rw [Tree.prune]
    split
    · exact (Valid.leaf hk hδ).freeze
    · exact .leaf hk hδ
  | @comm X Y o hx hy hi hr hc hl ho ihx ihy =>
    rw [Tree.prune]
    split
    · exact (Valid.comm hx hy hi hr hc hl ho).freeze
    refine .comm (ihx _) (ihy _) (by simpa using hi) (by simpa using hr)
      (by simpa using hc.meets hx hy) (by simpa using hl) ?_
    rw [prune_principal]
    rcases prune_step (A ∪ X.span.cells) Y with he | he
    · rwa [he]
    · exact .inl (he ▸ hx.principal_valid.len_pos)
  | inv0 hx hm hj ihx =>
    rw [Tree.prune]
    split
    · exact (Valid.inv0 hx hm hj).freeze
    · exact .inv0 (ihx _) (hm.prune _) (by simpa using hj)
  | inv1 hx hm hy ha hj ihx ihy =>
    rw [Tree.prune]
    split
    · exact (Valid.inv1 hx hm hy ha hj).freeze
    · exact .inv1 (ihx _) (hm.prune _) (ihy _) (ha.prune _ _) (by simpa using hj)
  | inv2 hx hm hy ha hz ha' hj ihx ihy ihz =>
    rw [Tree.prune]
    split
    · exact (Valid.inv2 hx hm hy ha hz ha' hj).freeze
    · exact .inv2 (ihx _) (hm.prune _) (ihy _) (ha.prune _ _)
        (ihz _) (ha'.prune _ _) (by simpa using hj)

lemma Valid.visible (h : T.Valid) (A : Finset ℤ) : Visible A (Tree.prune A T) := by
  induction h generalizing A with
  | leaf =>
    rw [Tree.prune]
    split
    · exact ‹_›
    · exact private_iff.mpr ‹_›
  | comm _ _ _ _ hc _ _ ihx ihy =>
    rw [Tree.prune]
    split
    · exact ‹_›
    · simp only [Visible,prune_span]
      exact ⟨private_iff.mpr ‹_›,by simpa only [Contact,prune_span,prune_shift] using hc,
        ihx _,ihy _⟩
  | inv0 _ _ _ ihx =>
    rw [Tree.prune]
    split
    · exact ‹_›
    · exact ⟨private_iff.mpr ‹_›,ihx _⟩
  | inv1 _ _ _ _ _ ihx ihy =>
    rw [Tree.prune]
    split
    · exact ‹_›
    · simp only [Visible,prune_span]
      exact ⟨private_iff.mpr ‹_›,ihx _,ihy _⟩
  | inv2 _ _ _ _ _ _ _ ihx ihy ihz =>
    rw [Tree.prune]
    split
    · exact ‹_›
    · simp only [Visible,prune_span]
      exact ⟨private_iff.mpr ‹_›,ihx _,ihy _,ihz _⟩

end Mbl.Heisenberg.Rotation.Tree
