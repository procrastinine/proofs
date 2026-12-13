module

public import Mbl.Heisenberg.Trees.Pivot

/-!
# Comparing losses across a commutator

Each child is allowed to discard one contact per list when the other
child is stopped. One additional singleton comparison suffices if the
second child is stopped and the inverse is still present. When both
children retain a private point, the inverse mark fits between their
lists in the orientation specified by the new contact.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Tree

open Finset

variable {b : Grid} {X Y : Tree b} {A : Finset ℤ} {s : Config b.volume} {o : Bool}
  {k : Mode} {a : Point b} {F G : Groups b} {loss : Key b → ℝ} {H : ℝ}

def interleave (I J : Span) (F G : Groups b) (k : Mode) (a : Point b) : Groups b := fun j =>
  if j = k then F j ++ a :: G j else merge I J F G j

lemma total_interleave (loss : Key b → ℝ) (I J : Span) (F G : Groups b) (k : Mode)
    (a : Point b) : total loss (interleave I J F G k a) = total loss F + total loss G + loss a.g := by
  have hh (j : Mode) : Point.debit loss (interleave I J F G k a j) =
      Point.debit loss (F j) + Point.debit loss (G j) + if j = k then loss a.g else 0 := by
    by_cases h : j = k
    · simp [interleave,h,Point.debit]
      ring
    · simp [interleave,h,merge,Point.debit_merge]
  unfold total
  simp only [hh,sum_add_distrib]
  simp

lemma Frame.comm_left (fx : Frame (A ∪ Y.span.cells) X (Y.endpoint s (!o)) F)
    (hy : Y.Coded) (hi : X.isInv = true) (ha : a ∈ Tree.keep Y.span F k) :
    Retained A (X.comm Y o) s k a := by
  obtain ⟨ha,hc⟩ := keep_iff.mp ha
  have he : X.inner (Y.endpoint s (!o)) ⊆ (X.comm Y o).inner s :=
    List.Subset.trans (inner_subset _ _) (List.subset_append_left _ _)
  exact (fx.retains k a ha).lift subset_union_left (X.span.within_join_left Y.span)
    (level_inv hi).le he (fun hx => xor_preserves hx (fun h => hc (hy.supported h)))

lemma Frame.comm_right (fy : Frame (A ∪ X.span.cells) Y (X.endpoint s o) G)
    (hx : X.Coded) (hr : Y.isInv = false) (ho : Y.step.Precedes X.principal)
    (ha : a ∈ Tree.keep X.span G k) : Retained A (X.comm Y o) s k a := by
  obtain ⟨ha,hc⟩ := keep_iff.mp ha
  apply (fy.retains k a ha).regular (U := X.comm Y o) (B := A) (t := s) hr subset_union_left (X.span.within_join_right Y.span)
    ho.le (List.subset_append_right _ _)
  intro hy
  change axis k.1 a.y ∈ active b (xor X.shift Y.shift)
  rw [xor_comm]
  exact xor_preserves hy (fun h => hc (hx.supported h))

lemma Frame.comm (fx : Frame (A ∪ Y.span.cells) X (Y.endpoint s (!o)) F)
    (fy : Frame (A ∪ X.span.cells) Y (X.endpoint s o) G)
    (hx : X.Coded) (hy : Y.Coded) (hi : X.isInv = true) (hr : Y.isInv = false)
    (ho : Y.step.Precedes X.principal) :
    Frame A (X.comm Y o) s (merge X.span Y.span (Tree.keep Y.span F) (Tree.keep X.span G)) := by
  refine ⟨(fx.keep Y.span).merge_ordered (fy.keep X.span),?_⟩
  intro k a ha
  rcases Point.mem_merge.mp ha with ha | ha
  · exact fx.comm_left hy hi ha
  · exact fy.comm_right hx hr ho ha

lemma Frame.interleave (fx : Frame (A ∪ Y.span.cells) X (Y.endpoint s (!o)) F)
    (fy : Frame (A ∪ X.span.cells) Y (X.endpoint s o) G)
    (hx : X.Coded) (hy : Y.Coded) (hi : X.isInv = true) (hr : Y.isInv = false)
    (ho : Y.step.Precedes X.principal) (hh : Hit A X Y o s k a) :
    Frame A (X.comm Y o) s (Tree.interleave X.span Y.span (Tree.keep Y.span F) (Tree.keep X.span G) k a) := by
  have hf := fx.comm fy hx hy hi hr ho
  constructor
  · intro j
    by_cases h : j = k
    · subst j
      rw [Tree.interleave,ite_eq_left rfl]
      have hs := hf.ordered k
      change (Point.merge _ _ _ _ _).Pairwise _ at hs
      rw [Point.merge,ite_eq_left hh.left.le,List.pairwise_append] at hs
      refine List.pairwise_append.mpr ⟨hs.1,List.pairwise_cons.mpr ⟨?_,hs.2.1⟩,?_⟩
      · exact fun c hc => hh.after ((fy.keep X.span).retains k c hc)
      · intro c hc p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hh.before ((fx.keep Y.span).retains k c hc)
        · exact hs.2.2 c hc p hp
    · rw [Tree.interleave,ite_eq_right h]
      exact hf.ordered j
  · intro j c hc
    by_cases h : j = k
    · subst j
      rw [Tree.interleave,ite_eq_left rfl] at hc
      rcases List.mem_append.mp hc with h | h
      · exact fx.comm_left hy hi h
      rcases List.mem_cons.mp h with rfl | h
      · exact hh.retained
      · exact fy.comm_right hx hr ho h
    · rw [Tree.interleave,ite_eq_right h] at hc
      exact hf.retains j c hc

lemma comm_charge (loss : Key b → ℝ) (X Y : Tree b) (o : Bool) (s : Config b.volume)
    (hr : Y.isInv = false) :
    charge loss (X.comm Y o) s = ((X.keys (Y.endpoint s (!o))).map loss).sum +
      charge loss Y (X.endpoint s o) := by
  rw [charge,charge,inner_eq hr]
  simp [inner,isInv,keys]

lemma comm_pays (hn : 0 ≤ H)
    (px : Pays loss H X (Y.endpoint s (!o)) F)
    (py : Pays loss H Y (X.endpoint s o) G)
    (hx : total loss F ≤ total loss (Tree.keep Y.span F) + 4*H*Y.credit)
    (hy : total loss G ≤ total loss (Tree.keep X.span G) + 4*H*X.credit)
    (L : Groups b)
    (hc : charge loss (X.comm Y o) s + total loss (Tree.keep Y.span F) + total loss (Tree.keep X.span G) ≤
      charge loss X (Y.endpoint s (!o)) + charge loss Y (X.endpoint s o) +
        total loss L + H*Y.credit) :
    Pays loss H (X.comm Y o) s L := by
  have hp : 0 ≤ H*X.credit := by positivity
  unfold Pays at *
  rw [show (X.comm Y o).credit = 0 from rfl,
    show (X.comm Y o).stopLength = X.stopLength + Y.stopLength from rfl,
    Nat.cast_add,Nat.cast_zero]
  linarith

set_option maxHeartbeats 800000 in
lemma Covered.comm (hn : 0 ≤ H) (hx : X.Coded) (hy : Y.Coded) (hi : X.isInv = true)
    (hr : Y.isInv = false) (hl : X.principal.len ≤ Y.span.len) (ho : Y.step.Precedes X.principal)
    (hc : X.Contact Y) (vx : Visible (A ∪ Y.span.cells) X) (vy : Visible (A ∪ X.span.cells) Y)
    (ht : Tested (X.span.join Y.span) loss H)
    (cx : Covered (A ∪ Y.span.cells) X (Y.endpoint s (!o)) loss H)
    (cy : Covered (A ∪ X.span.cells) Y (X.endpoint s o) loss H) :
    Covered A (.comm X Y o) s loss H := by
  obtain ⟨F,fx,px⟩ := cx
  obtain ⟨G,fy,py⟩ := cy
  have tx := ht.smaller (X.span.within_join_left Y.span)
  have ty := ht.smaller (X.span.within_join_right Y.span)
  have hx' := fx.total_keep vy tx hn ((level_inv hi).le.trans hl)
  have hy' := fy.total_keep vx ty hn ((level_eq hr).le.trans (ho.le.trans hx.principal.length))
  have hh : 0 ≤ H*Y.credit := by positivity
  cases hsx : X.stopped with
  | true =>
    refine ⟨_,fx.comm fy hx hy hi hr ho,comm_pays hn px py hx' hy' _ ?_⟩
    rw [comm_charge _ _ _ _ _ hr,total_merge,keys_stopped hsx]
    have hz : charge loss X (Y.endpoint s (!o)) = 0 := by simp [charge,inner_stopped hsx]
    simp only [List.map_nil,List.sum_nil]
    linarith
  | false =>
    obtain ⟨g,he⟩ := hx.entry hi hsx (Y.endpoint s (!o))
    have hz : ((X.keys (Y.endpoint s (!o))).map loss).sum =
        loss g + charge loss X (Y.endpoint s (!o)) := by rw [he.split]; rfl
    cases hsy : Y.stopped with
    | true =>
      have hg : loss g ≤ H*Y.credit := by
        rw [credit_stopped hsy]
        exact (tx g he.valid he.inside).trans
          (mul_le_mul_of_nonneg_left (by exact_mod_cast he.level.le.trans hl) hn)
      refine ⟨_,fx.comm fy hx hy hi hr ho,comm_pays hn px py hx' hy' _ ?_⟩
      rw [comm_charge _ _ _ _ _ hr,total_merge,hz]
      linarith
    | false =>
      obtain ⟨k,a,ha,rfl⟩ := exists_hit hx hy hc
        (vx.private_iff.mpr hsx) (vy.private_iff.mpr hsy) he
      refine ⟨_,fx.interleave fy hx hy hi hr ho ha,comm_pays hn px py hx' hy' _ ?_⟩
      rw [comm_charge _ _ _ _ _ hr,total_interleave,hz]
      linarith

end Mbl.Heisenberg.Rotation.Tree
