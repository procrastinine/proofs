module

public import Mbl.Heisenberg.Trees.Survival

/-!
# Passing through inverse vertices

An inverse preserves the activity of its principal input. Auxiliary
inputs are diagonal, so they carry no contacts that still require
activity. Their other comparisons can be merged in spatial order.
The new mark itself is left for the parent.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Tree

open Finset

variable {b : Grid} {T U X Y Z : Tree b} {A B : Finset ℤ} {s t u : Config b.volume}
  {l r j j' : Bool} {J : Span} {k : Mode} {a : Point b}
  {F G L : Groups b} {loss : Key b → ℝ} {H : ℝ}

def Covered (A : Finset ℤ) (T : Tree b) (s : Config b.volume) (loss : Key b → ℝ) (H : ℝ) :=
  ∃ F, Frame A T s F ∧ Pays loss H T s F

lemma Pays.reduce (h : Pays loss H T s F) (hn : 0 ≤ H) :
    charge loss T s ≤ 5*H*T.stopLength + total loss F :=
  (le_add_of_nonneg_right (show 0 ≤ 5*H*T.credit by positivity)).trans h

lemma Retained.regular (h : Retained A T s k a) (hr : T.isInv = false)
    (hb : B ⊆ A) (hw : T.span.Within U.span) (hl : T.step.len ≤ U.level)
    (he : T.keys s ⊆ U.inner t)
    (ha : axis k.1 a.y ∈ active b T.shift → axis k.1 a.y ∈ active b U.shift) :
    Retained B U t k a :=
  h.lift hb hw ((level_eq hr).le.trans hl) (List.Subset.trans (T.inner_subset s) he) ha

lemma Retained.auxiliary (h : Retained A Y s k a) (hy : Y.Coded) (ha : Y.Aux X U.span)
    (hb : B ⊆ A) (hl : X.span.len ≤ U.level) (he : Y.keys s ⊆ U.inner t) :
    Retained B U t k a :=
  h.regular ha.regular hb ha.inside
    (hy.step_le.trans (ha.shorter.le.trans hl)) he (fun he => (ha.inactive he).elim)

lemma Frame.merge_three (hx : Frame (A ∪ Y.span.cells ∪ Z.span.cells) X s F)
    (hy : Frame (A ∪ X.span.cells ∪ Z.span.cells) Y t G)
    (hz : Frame (A ∪ X.span.cells ∪ Y.span.cells) Z u L) (hm : X.span.Meets Y.span)
    (k : Mode) :
    (merge (X.span.join Y.span) Z.span (merge X.span Y.span F G) L k).Pairwise
      Point.Earlier := by
  have hx' : Frame (A ∪ Z.span.cells ∪ Y.span.cells) X s F := by
    rwa [union_assoc,union_comm Z.span.cells,← union_assoc]
  have hy' : Frame (A ∪ Z.span.cells ∪ X.span.cells) Y t G := by
    rwa [union_assoc,union_comm Z.span.cells,← union_assoc]
  apply Point.pairwise_merge (A := A) (hx'.merge_ordered hy' k) (hz.ordered k)
  · intro p hp
    rcases Point.mem_merge.mp hp with hp | hp
    · exact (hx'.retains k p hp).located.widen (X.span.within_join_left _) subset_union_left
    · exact (hy'.retains k p hp).located.widen (X.span.within_join_right _) subset_union_left
  · intro p hp
    rw [hm.cells,← union_assoc]
    exact (hz.retains k p hp).located

lemma Covered.leaf (A : Finset ℤ) (k : ℤ) (δ s : Config b.volume) (loss : Key b → ℝ) (H : ℝ) :
    Covered A (.leaf k δ) s loss H := by
  exact ⟨empty b,frame_empty _ _ _,by simp [Pays,charge,inner,isInv,keys,credit,stopped,
    stopLength,tally]⟩

lemma Covered.stop (A : Finset ℤ) (J : Span) (δ : Config b.volume) (P : Span) (m : Bool)
    (s : Config b.volume) (loss : Key b → ℝ) (H : ℝ) :
    Covered A (.stop J δ P m) s loss H := by
  exact ⟨empty b,frame_empty _ _ _,by cases m <;>
    simp [Pays,charge,inner,isInv,keys,credit,stopped,stopLength,tally,span]⟩

lemma Covered.inv0 (hn : 0 ≤ H) (hx : X.Coded) (hm : X.Main J l r)
    (cx : Covered A X s loss H) :
    Covered A (.inv0 X J l r) s loss H := by
  obtain ⟨F,fx,px⟩ := cx
  refine ⟨F,⟨fx.ordered,?_⟩,?_⟩
  · intro k a ha
    exact (fx.retains k a ha).regular hm.regular (Subset.refl _) (hm.within hx.span)
      hm.earlier.le (List.Subset.refl _) id
  · have ph := px.reduce hn
    simp only [charge,inner_eq hm.regular] at ph
    simpa [Pays,charge,inner,isInv,keys,credit,stopped,stopLength,tally] using ph

lemma Covered.inv1 (hn : 0 ≤ H) (hx : X.Coded) (hm : X.Main J l r)
    (hy : Y.Coded) (ha : Y.Aux X J)
    (cx : Covered (A ∪ Y.span.cells) X s loss H)
    (cy : Covered (A ∪ X.span.cells) Y (X.endpoint s j) loss H) :
    Covered A (.inv1 X Y J l r j) s loss H := by
  obtain ⟨F,fx,px⟩ := cx
  obtain ⟨G,fy,py⟩ := cy
  refine ⟨merge X.span Y.span F G,⟨fx.merge_ordered fy,?_⟩,?_⟩
  · intro k a h
    rcases Point.mem_merge.mp h with h|h
    · exact (fx.retains k a h).regular hm.regular subset_union_left (hm.within hx.span)
        hm.earlier.le (List.subset_append_left _ _) id
    · exact (fy.retains k a h).auxiliary hy ha subset_union_left le_rfl
        (List.subset_append_right _ _)
  · have ph := px.reduce hn
    have ph' := py.reduce hn
    simp only [charge,inner_eq hm.regular,inner_eq ha.regular,stopLength] at ph ph'
    simp [Pays,charge,inner,isInv,keys,credit,stopped,stopLength,tally,total_merge]
    linarith

lemma Covered.inv2 (hn : 0 ≤ H) (hx : X.Coded) (hm : X.Main J l r)
    (hy : Y.Coded) (ha : Y.Aux X J) (hz : Z.Coded) (ha' : Z.Aux X J)
    (cx : Covered (A ∪ Y.span.cells ∪ Z.span.cells) X s loss H)
    (cy : Covered (A ∪ X.span.cells ∪ Z.span.cells) Y (X.endpoint s j) loss H)
    (cz : Covered (A ∪ X.span.cells ∪ Y.span.cells) Z (X.endpoint s j') loss H) :
    Covered A (.inv2 X Y Z J l r j j') s loss H := by
  obtain ⟨F,fx,px⟩ := cx
  obtain ⟨G,fy,py⟩ := cy
  obtain ⟨L,fz,pz⟩ := cz
  refine ⟨merge (X.span.join Y.span) Z.span (merge X.span Y.span F G) L,
    ⟨fx.merge_three fy fz ⟨ha.meets.2,ha.meets.1⟩,?_⟩,?_⟩
  · intro k a h
    rcases Point.mem_merge.mp h with h|h
    · rcases Point.mem_merge.mp h with h|h
      · exact (fx.retains k a h).regular hm.regular (subset_union_left.trans subset_union_left)
          (hm.within hx.span) hm.earlier.le
          (List.Subset.trans (List.subset_append_left _ _) (List.subset_append_left _ _)) id
      · exact (fy.retains k a h).auxiliary hy ha (subset_union_left.trans subset_union_left)
          le_rfl (List.Subset.trans (List.subset_append_right _ _) (List.subset_append_left _ _))
    · exact (fz.retains k a h).auxiliary hz ha' (subset_union_left.trans subset_union_left)
        le_rfl (List.subset_append_right _ _)
  · have ph := px.reduce hn
    have ph' := py.reduce hn
    have ph'' := pz.reduce hn
    simp only [charge,inner_eq hm.regular,inner_eq ha.regular,inner_eq ha'.regular,
      stopLength] at ph ph' ph''
    simp [Pays,charge,inner,isInv,keys,credit,stopped,stopLength,tally,total_merge]
    linarith

end Mbl.Heisenberg.Rotation.Tree
