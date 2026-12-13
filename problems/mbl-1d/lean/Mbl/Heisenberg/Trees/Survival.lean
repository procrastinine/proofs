module

public import Mbl.Heisenberg.Trees.Frame

/-!
# When can a contact disappear?

We discard any contact reached by the other child of a commutator.
A child with a private point cannot reach one, since it would have to
cross a private endpoint of the contact. Even a stopped child can reach
at most one contact per list. Every contact left over carries its
activity through the commutator, whenever that activity is needed.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Tree

open Finset

variable {b : Grid} {X Y : Tree b} {A : Finset ℤ} {s : Config b.volume}
  {I J : Span} {k : Mode} {F : Groups b} {loss : Key b → ℝ} {H : ℝ}

/-- Singleton comparisons on an interval and all its subintervals. -/
def Tested (I : Span) (loss : Key b → ℝ) (H : ℝ) :=
  ∀ g, g.Valid → g.span.Within I → loss g ≤ H*g.r

lemma Tested.smaller (h : Tested I loss H) (hw : J.Within I) : Tested J loss H :=
  fun g hg hi => h g hg (hi.trans hw)

def keep (J : Span) (F : Groups b) : Groups b := fun k =>
  (F k).filter fun a => decide (axis k.1 a.y ∉ J.cells)

def removed (J : Span) (F : Groups b) : Groups b := fun k =>
  (F k).filter fun a => decide (axis k.1 a.y ∈ J.cells)

lemma keep_iff {a : Point b} :
    a ∈ keep J F k ↔ a ∈ F k ∧ axis k.1 a.y ∉ J.cells :=
  List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)

lemma removed_iff {a : Point b} :
    a ∈ removed J F k ↔ a ∈ F k ∧ axis k.1 a.y ∈ J.cells :=
  List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)

lemma Frame.keep (h : Frame A X s F) (J : Span) : Frame A X s (Tree.keep J F) :=
  ⟨fun k => (h.ordered k).filter _,fun k _ ha => h.retains k _ (keep_iff.mp ha).1⟩

lemma Frame.removed_single (h : Frame (A ∪ J.cells) X s F) (k : Mode) :
    (removed J F k).length ≤ 1 := by
  have hp : (removed J F k).Pairwise Point.Earlier := (h.ordered k).filter _
  have hh (a : Point b) (ha : a ∈ removed J F k) :
      a.p ∉ (view k.1 J).cells ∧ a.q ∉ (view k.1 J).cells ∧ a.y ∈ (view k.1 J).cells := by
    obtain ⟨ha,hy⟩ := removed_iff.mp ha
    have hw := (h.retains k a ha).located
    exact ⟨fun h' => hw.left_private (mem_union_right _ (mem_view.mp h')),
      fun h' => hw.right_private (mem_union_right _ (mem_view.mp h')),mem_view.mpr hy⟩
  by_contra! hn
  have h₀ := hh _ (List.getElem_mem (show 0 < (removed J F k).length by omega))
  have h₁ := hh _ (List.getElem_mem (show 1 < (removed J F k).length by omega))
  have he := List.pairwise_iff_getElem.mp hp 0 1 (by omega) hn (by omega)
  exact he.escape h₁.1 h₀.2.1 h₀.2.2 h₁.2.2

lemma Frame.removed_charge (h : Frame (A ∪ Y.span.cells) X s F)
    (hy : Visible (A ∪ X.span.cells) Y) (ht : Tested X.span loss H)
    (hn : 0 ≤ H) (hl : X.level ≤ Y.span.len) (k : Mode) :
    Point.debit loss (removed Y.span F k) ≤ H*Y.credit := by
  have hc (a : Point b) (ha : a ∈ removed Y.span F k) : loss a.g ≤ H*Y.credit := by
    obtain ⟨ha,hy'⟩ := removed_iff.mp ha
    have hw := h.retains k a ha
    have hs : Y.stopped = true := by
      cases he : Y.stopped with
      | true => rfl
      | false =>
        obtain ⟨p,hp,hp'⟩ := hy.private_iff.mpr he
        have hv : Private X.span.cells Y.span :=
          ⟨p,hp,fun hh => hp' (mem_union_right _ hh)⟩
        exact (hw.located.no_contact subset_union_right hv hy').elim
    rw [credit_stopped hs]
    exact (ht a.g hw.sound.valid hw.inside).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hw.level.trans hl) hn)
  have hh := h.removed_single k
  generalize removed Y.span F k = u at hc hh ⊢
  cases u with
  | nil => simpa [Point.debit] using (mul_nonneg hn (Nat.cast_nonneg Y.credit))
  | cons a u =>
    have hu : u = [] := by simpa using hh
    subst u
    simpa [Point.debit] using hc a (by simp)

lemma Frame.total_keep (h : Frame (A ∪ Y.span.cells) X s F)
    (hy : Visible (A ∪ X.span.cells) Y) (ht : Tested X.span loss H)
    (hn : 0 ≤ H) (hl : X.level ≤ Y.span.len) :
    total loss F ≤ total loss (Tree.keep Y.span F) + 4*H*Y.credit := by
  have he : total loss (removed Y.span F) + total loss (Tree.keep Y.span F) = total loss F := by
    rw [total,total,total,← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    exact List.sum_map_filter_add_sum_map_filter_not
      (fun a => axis k.1 a.y ∈ Y.span.cells) (fun a => loss a.g) (F k)
  have hm : total loss (removed Y.span F) ≤ 4*(H*Y.credit) := by
    have hsum := sum_le_sum (s := (univ : Finset Mode))
      (fun k _ => h.removed_charge hy ht hn hl k)
    simpa [total,Mode,sum_const,nsmul_eq_mul] using hsum
  linarith

end Mbl.Heisenberg.Rotation.Tree
