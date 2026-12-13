module

public import Mbl.Heisenberg.Trees.Inverse

/-!
# Choosing the active cell at a commutator

For an inverse with a private cell on each side of the contact, orient
the line from the inverse to the other child. The last active cell of
the inverse gives the pivot. If the inverse is inactive throughout the
other child, choose a contact active there instead. It remains active
in the product, so the same construction can be iterated.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Tree

open Finset

variable {b : Grid} {X Y : Tree b} {A : Finset ℤ} {s t : Config b.volume}
  {o : Bool} {k : Mode} {a c : Point b} {g : Key b}

lemma Contact.choose (h : X.Contact Y) (hx : X.Coded) (hy : Y.Coded) :
    ∃ (c : Bool) (y : ℤ), y ∈ X.span.cells ∧ y ∈ Y.span.cells ∧
      (c = false → y ∈ active b X.shift) ∧
      (c = true → y ∈ active b (xor X.shift Y.shift)) := by
  by_cases ha : ∃ y ∈ active b X.shift, y ∈ Y.span.cells
  · obtain ⟨y,hy,hy'⟩ := ha
    exact ⟨false,y,hx.supported hy,hy',fun _ => hy,by simp⟩
  · obtain ⟨y,hy',hx'⟩ := h.resolve_left ha
    have hn : y ∉ active b X.shift := fun hz => ha ⟨y,hz,hy.supported hy'⟩
    exact ⟨true,y,hx',hy.supported hy',by simp,
      fun _ => by rw [xor_comm]; exact xor_preserves hy' hn⟩

structure Hit (A : Finset ℤ) (X Y : Tree b) (o : Bool) (s : Config b.volume)
    (k : Mode) (a : Point b) : Prop where
  retained : Retained A (X.comm Y o) s k a
  left : (view k.1 X.span).lo < (view k.1 Y.span).lo
  right : (view k.1 X.span).hi < (view k.1 Y.span).hi
  start : a.z = (view k.1 Y.span).lo
  finish : a.e = (view k.1 X.span).hi
  direct : k.2 = false → a.y ≤ a.x
  last : ∀ i ∈ active b X.shift, axis k.1 i ≤ a.x

lemma Hit.before (h : Hit A X Y o s k a)
    (hc : Retained (A ∪ Y.span.cells) X t k c) : Point.Earlier c a := by
  have hq := (Span.mem_cells.mp hc.located.right).2
  have hn : c.q ∉ (view k.1 Y.span).cells :=
    fun hh => hc.located.right_private (mem_union_right _ (mem_view.mp hh))
  have hz : c.q < a.z := by
    rw [Span.mem_cells] at hn
    rw [h.start]
    have := h.right
    omega
  refine ⟨?_,.inl hz⟩
  cases he : k.2 with
  | false =>
    exact c.zy.trans (c.ye.trans (c.eq.le.trans (hz.le.trans (a.zy.trans (h.direct he)))))
  | true =>
    have hy := h.last _ (hc.live he)
    rw [axis_axis] at hy
    exact c.zy.trans hy

lemma Hit.after (h : Hit A X Y o s k a)
    (hc : Retained (A ∪ X.span.cells) Y t k c) : Point.Earlier a c := by
  have hp := (Span.mem_cells.mp hc.located.left).1
  have hn : c.p ∉ (view k.1 X.span).cells :=
    fun hh => hc.located.left_private (mem_union_right _ (mem_view.mp hh))
  refine ⟨h.start.le.trans (Span.mem_cells.mp hc.located.active).1,.inr ?_⟩
  rw [Span.mem_cells] at hn
  rw [h.finish]
  have := h.left
  omega

lemma orient_private (hp : Private (A ∪ Y.span.cells) X.span)
    (hq : Private (A ∪ X.span.cells) Y.span) :
    ∃ (d : Bool) (p q : ℤ), p ∈ (view d X.span).cells ∧ q ∈ (view d Y.span).cells ∧
      axis d p ∉ A ∧ axis d q ∉ A ∧ p < (view d Y.span).lo ∧ (view d X.span).hi < q := by
  obtain ⟨p,hp,hp'⟩ := hp
  obtain ⟨q,hq,hq'⟩ := hq
  have hpY : p ∉ Y.span.cells := fun h => hp' (mem_union_right _ h)
  have hqX : q ∉ X.span.cells := fun h => hq' (mem_union_right _ h)
  have hpA : p ∉ A := fun h => hp' (mem_union_left _ h)
  have hqA : q ∉ A := fun h => hq' (mem_union_left _ h)
  by_cases h : X.span.lo ≤ Y.span.lo
  · obtain ⟨hl,hr⟩ := Point.separated h hp hpY hq hqX
    exact ⟨true,p,q,hp,hq,hpA,hqA,hl,hr⟩
  · obtain ⟨hl,hr⟩ := Point.separated (le_of_not_ge h) hq hqX hp hpY
    refine ⟨false,axis false p,axis false q,axis_mem.mpr hp,axis_mem.mpr hq,
      by rw [axis_axis]; exact hpA,by rw [axis_axis]; exact hqA,?_,?_⟩
    · simpa [view,axis] using hr
    · simpa [view,axis] using hl

set_option maxHeartbeats 800000 in
lemma exists_hit (hx : X.Coded) (hy : Y.Coded) (hc : X.Contact Y)
    (hp : Private (A ∪ Y.span.cells) X.span) (hq : Private (A ∪ X.span.cells) Y.span)
    (he : Entry X (Y.endpoint s (!o)) g) :
    ∃ k a, Hit A X Y o s k a ∧ a.g = g := by
  obtain ⟨d,p,q,hpx,hqy,hpa,hqa,hpl,hqr⟩ := orient_private (X := X) (Y := Y) hp hq
  obtain ⟨mode,y,hyx,hyy,hdir,hlive⟩ := hc.choose hx hy
  have hne : (active b X.shift).Nonempty := he.activity ▸ he.valid.changed
  obtain ⟨x,hx',hmax⟩ := exists_max_image (active b X.shift) (axis d) hne
  have hxy := Span.mem_cells.mp (axis_mem.mpr hyx : axis d y ∈ (view d X.span).cells)
  have hyy' := Span.mem_cells.mp (axis_mem.mpr hyy : axis d y ∈ (view d Y.span).cells)
  have hxx : axis d x ∈ (view d X.span).cells := axis_mem.mpr (hx.supported hx')
  let a : Point b := ⟨g,p,(view d Y.span).lo,axis d y,(view d X.span).hi,q,axis d x,
    hpl,hyy'.1,hxy.2,hqr,(Span.mem_cells.mp hxx).2⟩
  have hwx := view_within d (X.span.within_join_left Y.span)
  have hwy := view_within d (X.span.within_join_right Y.span)
  refine ⟨(d,mode),a,?_,rfl⟩
  refine ⟨?_,(Span.mem_cells.mp hpx).1.trans_lt hpl,hqr.trans_le (Span.mem_cells.mp hqy).2,
    rfl,rfl,fun hm => hmax _ (hdir hm),hmax⟩
  refine ⟨⟨hwx.cells_subset hpx,hwy.cells_subset hqy,hwx.cells_subset hxx,hpa,hqa⟩,
    ⟨he.valid,?_,(view_within d he.inside).2⟩,he.inside.trans (X.span.within_join_left Y.span),
    ?_,he.level.le,?_⟩
  · change axis d (axis d x) ∈ g.change
    rwa [axis_axis,he.activity]
  · change g ∈ X.keys (Y.endpoint s (!o)) ++ Y.keys (X.endpoint s o)
    rw [he.split]
    exact List.mem_append_left _ List.mem_cons_self
  · intro hm
    change axis d (axis d y) ∈ active b (xor X.shift Y.shift)
    rw [axis_axis]
    exact hlive hm

end Mbl.Heisenberg.Rotation.Tree
