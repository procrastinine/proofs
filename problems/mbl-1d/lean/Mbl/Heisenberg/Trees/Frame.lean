module

public import Mbl.Heisenberg.Trees.Thin

/-!
# The four lists of retained comparisons

The first flag chooses increasing or decreasing coordinates. The second
flag distinguishes contacts already active in the inverse from those
whose activity must survive on the way to the root. We set aside the
mark of a root inverse until it is paired with a commutator.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Tree

open Finset

variable {b : Grid} {T U X Y : Tree b} {A B : Finset ℤ} {s t : Config b.volume}
  {l r : Bool} {J : Span} {g : Key b}

lemma Coded.supported (h : T.Coded) : active b T.shift ⊆ T.span.cells := by
  induction h with
  | leaf _ hδ | stop _ hδ => exact hδ
  | @comm X Y _ _ _ _ _ _ _ _ hx hy =>
    exact (active_xor X.shift Y.shift).trans (union_subset
      (hx.trans (X.span.within_join_left Y.span).cells_subset)
      (hy.trans (X.span.within_join_right Y.span).cells_subset))
  | inv0 hX hm _ hx | inv1 hX hm _ _ _ hx _ | inv2 hX hm _ _ _ _ _ hx _ _ =>
    exact hx.trans (hm.within hX.span).cells_subset

lemma xor_preserves {x y : Config b.volume} {i : ℤ}
    (hx : i ∈ active b x) (hy : i ∉ active b y) : i ∈ active b (xor x y) := by
  obtain ⟨j,hj,rfl⟩ := mem_active.mp hx
  have hz : y j = false := by
    cases he : y j
    · rfl
    · exact (hy (mem_active.mpr ⟨j,he,rfl⟩)).elim
  exact mem_active.mpr ⟨j,by simp [xor,hj,hz],rfl⟩

lemma Aux.inactive (h : Y.Aux X J) {i : ℤ} : i ∉ active b Y.shift := by
  rw [h.diagonal]
  simp [mem_active]

def inner (T : Tree b) (s : Config b.volume) : List (Key b) :=
  if T.isInv then (T.keys s).tail else T.keys s

def level (T : Tree b) := if T.isInv then T.principal.len else T.step.len

def credit (T : Tree b) := if T.stopped then T.span.len else 0

def charge (loss : Key b → ℝ) (T : Tree b) (s : Config b.volume) :=
  ((T.inner s).map loss).sum

lemma inner_eq (h : T.isInv = false) (s : Config b.volume) : T.inner s = T.keys s := by
  simp [inner,h]

lemma level_eq (h : T.isInv = false) : T.level = T.step.len := by simp [level,h]

lemma level_inv (h : T.isInv = true) : T.level = T.principal.len := by simp [level,h]

lemma inner_subset (T : Tree b) (s : Config b.volume) : T.inner s ⊆ T.keys s := by
  unfold inner
  split
  · exact List.tail_subset _
  · exact List.Subset.refl _

lemma keys_stopped (h : T.stopped = true) (s : Config b.volume) : T.keys s = [] := by
  cases T <;> simp [stopped] at h
  rfl

lemma credit_stopped (h : T.stopped = true) : T.credit = T.span.len := by simp [credit,h]

lemma inner_stopped (h : T.stopped = true) (s : Config b.volume) : T.inner s = [] := by
  simp [inner,keys_stopped h s]

/-- Geometry of a single pending denominator. -/
structure Entry (T : Tree b) (s : Config b.volume) (g : Key b) : Prop where
  valid : g.Valid
  level : g.r = T.principal.len
  inside : g.span.Within T.span
  activity : g.change = active b T.shift
  split : T.keys s = g :: T.inner s

lemma Main.entry_data (h : X.Main J l r) (hx : X.Coded) (s : Config b.volume) :
    (X.key J l r s).Valid ∧ (X.key J l r s).change = active b X.shift :=
  ⟨Key.transition_valid hx.span (h.corner_valid hx.span) h.inside
      ((J.corner_within l r).trans h.outside) h.change hx.supported s,
    Key.transition_change (hx.supported.trans (h.in_corner hx.span).cells_subset) _ _⟩

lemma Coded.entry (h : T.Coded) (hi : T.isInv = true) (hs : T.stopped = false)
    (s : Config b.volume) : ∃ g, Entry T s g := by
  cases h with
  | leaf | comm => simp [isInv] at hi
  | stop => simp [stopped] at hs
  | @inv0 X J l r hx hm _ | @inv1 X _ J l r _ hx hm _ _ _
  | @inv2 X _ _ J l r _ _ hx hm _ _ _ _ _ =>
    have hd := hm.entry_data hx s
    exact ⟨X.key J l r s,hd.1,rfl,J.corner_within l r,hd.2,rfl⟩

abbrev Mode := Bool × Bool
abbrev Groups (b : Grid) := Mode → List (Point b)

variable {k : Mode} {a : Point b} {F G : Groups b}

/-- Conditions on a surviving point at the current vertex. -/
structure Retained (A : Finset ℤ) (T : Tree b) (s : Config b.volume)
    (k : Mode) (a : Point b) : Prop where
  located : Point.Located k.1 A T.span a
  sound : Point.Sound k.1 a
  inside : a.g.span.Within T.span
  listed : a.g ∈ T.inner s
  level : a.g.r ≤ T.level
  live : k.2 = true → axis k.1 a.y ∈ active b T.shift

lemma Retained.lift (h : Retained A T s k a) (hb : B ⊆ A) (hw : T.span.Within U.span)
    (hl : T.level ≤ U.level) (he : T.inner s ⊆ U.inner t)
    (ha : axis k.1 a.y ∈ active b T.shift → axis k.1 a.y ∈ active b U.shift) :
    Retained B U t k a :=
  ⟨h.located.widen hw hb,h.sound,h.inside.trans hw,he h.listed,h.level.trans hl,
    fun hc => ha (h.live hc)⟩

structure Frame (A : Finset ℤ) (T : Tree b) (s : Config b.volume) (F : Groups b) : Prop where
  ordered : ∀ k, (F k).Pairwise Point.Earlier
  retains : ∀ k, ∀ a ∈ F k, Retained A T s k a

def total (loss : Key b → ℝ) (F : Groups b) := ∑ k, Point.debit loss (F k)

def Pays (loss : Key b → ℝ) (H : ℝ) (T : Tree b) (s : Config b.volume) (F : Groups b) :=
  charge loss T s + 5*H*T.credit ≤ 5*H*T.stopLength + total loss F

def empty (b : Grid) : Groups b := fun _ => []

lemma frame_empty (A : Finset ℤ) (T : Tree b) (s : Config b.volume) :
    Frame A T s (empty b) := by
  exact ⟨fun _ => .nil,fun _ a h => by simp [empty] at h⟩

@[simp] lemma total_empty (loss : Key b → ℝ) : total loss (empty b) = 0 := by
  simp [total,empty,Point.debit]

def merge (I J : Span) (F G : Groups b) : Groups b := fun k =>
  Point.merge k.1 I J (F k) (G k)

lemma total_merge (loss : Key b → ℝ) (I J : Span) (F G : Groups b) :
    total loss (merge I J F G) = total loss F + total loss G := by
  simp only [total,merge,Point.debit_merge,sum_add_distrib]

lemma Frame.merge_ordered (hx : Frame (A ∪ Y.span.cells) X s F)
    (hy : Frame (A ∪ X.span.cells) Y t G) (k : Mode) :
    (merge X.span Y.span F G k).Pairwise Point.Earlier :=
  Point.pairwise_merge (hx.ordered k) (hy.ordered k)
    (fun a ha => (hx.retains k a ha).located) (fun a ha => (hy.retains k a ha).located)

lemma Frame.stopped (h : Frame A T s F) (hs : T.stopped = true) :
    F = empty b := by
  funext k
  exact List.eq_nil_iff_forall_not_mem.mpr fun a ha => by
    have := (h.retains k a ha).listed
    rw [inner_stopped hs s] at this
    exact List.not_mem_nil this

end Mbl.Heisenberg.Rotation.Tree
