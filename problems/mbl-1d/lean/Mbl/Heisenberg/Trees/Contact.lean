module

public import Mbl.Heisenberg.Trees.Half

/-!
# Ordering contacts by a separating cell

We use coordinates increasing in the direction being tested. Write p
and q for private cells in the inverse and the other child, and z for the
first cell of the latter. The contact y lies between z and the end e of
the inverse. The variable x records an active cell of the inverse.

For two retained contacts a and b in order, the end of a is strictly
before the separating cell of b. The separating cell of a is at most
the active cell of b. These two inequalities suffice to thin the list
into ordered tests. A private cell between the contacts also ensures
that a stopped interval can cancel at most one member of the list.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Tree

open Finset

variable {b : Grid} {I J K : Span} {d : Bool} {x : ℤ} {A : Finset ℤ}

def axis (d : Bool) (x : ℤ) := if d then x else -x
def view (d : Bool) (I : Span) : Span := if d then I else ⟨-I.hi,-I.lo⟩

@[simp] lemma axis_axis (d : Bool) (x : ℤ) : axis d (axis d x) = x := by
  cases d <;> simp [axis]

@[simp] lemma mem_view : x ∈ (view d I).cells ↔ axis d x ∈ I.cells := by
  cases d <;> simp [axis,view]; omega

@[simp] lemma axis_mem : axis d x ∈ (view d I).cells ↔ x ∈ I.cells := by rw [mem_view,axis_axis]

lemma view_within (d : Bool) (h : I.Within J) : (view d I).Within (view d J) := by
  cases d <;> simp [view,Span.Within] at * <;> omega

lemma view_join (d : Bool) (I J : Span) :
    view d (I.join J) = (view d I).join (view d J) := by
  cases d <;> simp [view,Span.join]

lemma view_meets (d : Bool) (h : I.Meets J) : (view d I).Meets (view d J) := by
  cases d <;> simp [view,Span.Meets] at * <;> omega

structure Point (b : Grid) where
  g : Key b
  p : ℤ
  z : ℤ
  y : ℤ
  e : ℤ
  q : ℤ
  x : ℤ
  pz : p < z
  zy : z ≤ y
  ye : y ≤ e
  eq : e < q
  xe : x ≤ e

namespace Point

variable {a c : Point b} {u v : List (Point b)}

/-- The list order carries both a private separator and a lower bound on
the next available active cell. -/
structure Earlier (a c : Point b) : Prop where
  start : a.z ≤ c.x
  separate : a.q < c.z ∨ a.e < c.p

lemma Earlier.reach (h : Earlier a c) : a.e < c.z := by
  rcases h.separate with h | h
  · exact a.eq.trans h
  · exact h.trans c.pz

lemma Earlier.strict (h : Earlier a c) : a.z < c.z :=
  (a.zy.trans a.ye).trans_lt h.reach

lemma y_mem (hp : a.p ∈ I.cells) (hq : a.q ∈ I.cells) : a.y ∈ I.cells :=
  Span.mem_cells.mpr ⟨(Span.mem_cells.mp hp).1.trans (a.pz.le.trans a.zy),
    a.ye.trans (a.eq.le.trans (Span.mem_cells.mp hq).2)⟩

lemma Earlier.escape (h : Earlier a c) (hp : c.p ∉ I.cells) (hq : a.q ∉ I.cells)
    (ha : a.y ∈ I.cells) (hc : c.y ∈ I.cells) : False := by
  have hl := (Span.mem_cells.mp ha).1
  have hr := (Span.mem_cells.mp hc).2
  rcases h.separate with h | h
  · exact hq (Span.mem_cells.mpr
      ⟨hl.trans (a.ye.trans a.eq.le),h.le.trans (c.zy.trans hr)⟩)
  · exact hp (Span.mem_cells.mpr
      ⟨hl.trans (a.ye.trans h.le),c.pz.le.trans (c.zy.trans hr)⟩)

/-- Private endpoints, together with the location of the active cell. -/
structure Located (d : Bool) (A : Finset ℤ) (I : Span) (a : Point b) : Prop where
  left : a.p ∈ (view d I).cells
  right : a.q ∈ (view d I).cells
  active : a.x ∈ (view d I).cells
  left_private : axis d a.p ∉ A
  right_private : axis d a.q ∉ A

lemma Located.widen (h : Located d A I a) (hw : I.Within J) {B : Finset ℤ} (hb : B ⊆ A) :
    Located d B J a := by
  have hs := (view_within d hw).cells_subset
  exact ⟨hs h.left,hs h.right,hs h.active,fun hp => h.left_private (hb hp),
    fun hq => h.right_private (hb hq)⟩

lemma Located.no_contact (h : Located d A I a) (hj : J.cells ⊆ A)
    (hp : Private I.cells J) : axis d a.y ∉ J.cells := by
  obtain ⟨i,hi,hi'⟩ := hp
  intro hy
  have h₁ := Span.mem_cells.mp h.left
  have h₂ := Span.mem_cells.mp h.right
  have h₃ := Span.mem_cells.mp (axis_mem.mpr hi : axis d i ∈ (view d J).cells)
  have h₄ : axis d i ∉ (view d I).cells := fun h => hi' (axis_mem.mp h)
  have h₅ := Span.mem_cells.mp (mem_view.mpr hy)
  have h₆ : a.p ∉ (view d J).cells := fun hm => h.left_private (hj (mem_view.mp hm))
  have h₇ : a.q ∉ (view d J).cells := fun hm => h.right_private (hj (mem_view.mp hm))
  have := a.pz
  have := a.zy
  have := a.ye
  have := a.eq
  rw [Span.mem_cells] at h₄ h₆ h₇
  omega

lemma separated {p q : ℤ} (hl : I.lo ≤ J.lo) (hp : p ∈ I.cells) (hp' : p ∉ J.cells)
    (hq : q ∈ J.cells) (hq' : q ∉ I.cells) : p < J.lo ∧ I.hi < q := by
  simp only [Span.mem_cells] at *
  omega

lemma Located.before (ha : Located d (A ∪ J.cells) I a)
    (hc : Located d (A ∪ I.cells) J c) (hl : (view d I).lo ≤ (view d J).lo) :
    Earlier a c := by
  have h₁ : a.q ∉ (view d J).cells :=
    fun h => ha.right_private (mem_union_right _ (mem_view.mp h))
  have h₂ : c.p ∉ (view d I).cells :=
    fun h => hc.left_private (mem_union_right _ (mem_view.mp h))
  have h := (separated hl ha.right h₁ hc.left h₂).1
  exact ⟨a.zy.trans (a.ye.trans (a.eq.le.trans
    (h.le.trans (Span.mem_cells.mp hc.active).1))),
    .inl (h.trans_le (Span.mem_cells.mp hc.left).1 |>.trans c.pz)⟩

def merge (d : Bool) (I J : Span) (u v : List (Point b)) :=
  if (view d I).lo ≤ (view d J).lo then u ++ v else v ++ u

lemma merge_perm (d : Bool) (I J : Span) (u v : List (Point b)) :
    (merge d I J u v).Perm (u ++ v) := by
  unfold merge
  split
  · exact List.Perm.refl _
  · exact List.perm_append_comm

lemma mem_merge : a ∈ merge d I J u v ↔ a ∈ u ∨ a ∈ v :=
  (merge_perm d I J u v).mem_iff.trans List.mem_append

lemma pairwise_merge (hu : u.Pairwise Earlier) (hv : v.Pairwise Earlier)
    (hl : ∀ a ∈ u, Located d (A ∪ J.cells) I a)
    (hr : ∀ a ∈ v, Located d (A ∪ I.cells) J a) :
    (merge d I J u v).Pairwise Earlier := by
  unfold merge
  split
  next h => exact List.pairwise_append.mpr ⟨hu,hv,fun _ ha _ hc => (hl _ ha).before (hr _ hc) h⟩
  next h =>
    exact List.pairwise_append.mpr ⟨hv,hu,fun _ ha _ hc => (hr _ ha).before (hl _ hc) (le_of_not_ge h)⟩

end Point
end Mbl.Heisenberg.Rotation.Tree
