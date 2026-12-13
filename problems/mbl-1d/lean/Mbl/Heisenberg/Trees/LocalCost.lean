module

public import Mbl.Heisenberg.Trees.Commutator

/-!
# Paying for the marks above the stops

A stopped subtree contributes no mark. At the other vertices we use
the four lists of surviving contacts, the singleton comparisons charged
to stops, and at most one additional root comparison. The cost here is
proportional to the coding weight of the pruned tree.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Tree

open Finset

variable {b : Grid} {T : Tree b} {A : Finset ℤ} {s : Config b.volume}
  {F : Groups b} {loss : Key b → ℝ} {H : ℝ}

theorem Coded.covered (h : T.Coded) (hv : Visible A T)
    (ht : Tested T.span loss H) (hn : 0 ≤ H) (s : Config b.volume) :
    Covered A T s loss H := by
  induction h generalizing A s with
  | leaf => exact .leaf _ _ _ _ _ _
  | stop => exact .stop _ _ _ _ _ _ _ _
  | @comm X Y o hx hy hi hr _ hl ho ihx ihy =>
    obtain ⟨_,hc,vx,vy⟩ := hv
    exact .comm hn hx hy hi hr hl ho hc vx vy ht
      (ihx vx (ht.smaller (X.span.within_join_left Y.span)) _)
      (ihy vy (ht.smaller (X.span.within_join_right Y.span)) _)
  | inv0 hx hm _ ihx =>
    exact .inv0 hn hx hm (ihx hv.2 (ht.smaller (hm.within hx.span)) _)
  | inv1 hx hm hy ha _ ihx ihy =>
    exact .inv1 hn hx hm hy ha
      (ihx hv.2.1 (ht.smaller (hm.within hx.span)) _)
      (ihy hv.2.2 (ht.smaller ha.inside) _)
  | inv2 hx hm hy ha hz ha' _ ihx ihy ihz =>
    exact .inv2 hn hx hm hy ha hz ha'
      (ihx hv.2.1 (ht.smaller (hm.within hx.span)) _)
      (ihy hv.2.2.1 (ht.smaller ha.inside) _)
      (ihz hv.2.2.2 (ht.smaller ha'.inside) _)

lemma Frame.per_list (hf : Frame A T s F) (h : T.Coded)
    (hl : ∀ u ∈ tests b T.span T.weight, (u.map loss).sum ≤ H*T.weight) (k : Mode) :
    Point.debit loss (F k) ≤ 212*(H*T.weight) := by
  refine Point.debit_le loss (hf.ordered k) (fun a ha => (hf.retains k a ha).sound) ?_
  intro v ho hv
  apply hl v
  refine mem_tests_iff.mpr ⟨T,h,rfl,rfl,s,?_,ho,?_,?_⟩
  · intro g hg
    obtain ⟨a,ha,rfl⟩ := hv g hg
    exact T.inner_subset s (hf.retains k a ha).listed
  · intro g hg
    obtain ⟨a,ha,rfl⟩ := hv g hg
    exact (hf.retains k a ha).sound.valid
  · intro g hg
    obtain ⟨a,ha,rfl⟩ := hv g hg
    exact (hf.retains k a ha).inside

lemma Frame.total_bound (hf : Frame A T s F) (h : T.Coded)
    (hl : ∀ u ∈ tests b T.span T.weight, (u.map loss).sum ≤ H*T.weight) :
    total loss F ≤ 848*(H*T.weight) := by
  have hh := sum_le_sum (s := (univ : Finset Mode)) (fun k _ => hf.per_list h hl k)
  simp [Mode,sum_const,nsmul_eq_mul] at hh
  unfold total
  linarith

lemma Coded.root (h : T.Coded) (ht : Tested T.span loss H) (hn : 0 ≤ H) (s : Config b.volume) :
    T.cost loss s ≤ 3*(charge loss T s + H*T.span.len) := by
  have hp : 0 ≤ H*T.span.len := by positivity
  unfold cost
  cases hi : T.isInv with
  | false =>
    rw [charge,inner_eq hi]
    linarith
  | true =>
    cases hs : T.stopped with
    | true =>
      rw [charge,keys_stopped hs,inner_stopped hs]
      simp only [List.map_nil,List.sum_nil]
      linarith
    | false =>
      obtain ⟨g,hg⟩ := h.entry hi hs s
      have hz := (ht g hg.valid hg.inside).trans
        (mul_le_mul_of_nonneg_left (show (g.r:ℝ) ≤ T.span.len by exact_mod_cast hg.valid.scale.trans hg.inside.length) hn)
      rw [hg.split,List.map_cons,List.sum_cons,charge]
      linarith

theorem Coded.cost_bound (h : T.Coded) (hv : Visible A T)
    (ht : Tested T.span loss H) (hn : 0 ≤ H)
    (hl : ∀ u ∈ tests b T.span T.weight, (u.map loss).sum ≤ H*T.weight)
    (s : Config b.volume) : T.cost loss s ≤ 2922*H*T.weight := by
  obtain ⟨F,hf,hp⟩ := h.covered hv ht hn s
  have hh := hp.reduce hn
  have hu := hf.total_bound h hl
  have hw := mul_le_mul_of_nonneg_left
    (show (T.span.len:ℝ) ≤ 121 * T.weight by exact_mod_cast h.width) hn
  have ht' : T.stopLength ≤ T.weight := by have := T.weight_eq; omega
  have hs := mul_le_mul_of_nonneg_left
    (show (T.stopLength:ℝ) ≤ T.weight by exact_mod_cast ht') hn
  linarith [h.root ht hn s]

end Mbl.Heisenberg.Rotation.Tree
