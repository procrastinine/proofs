module

public import Mbl.Heisenberg.Trees.LocalCost

/-!
# Induction across stopped subtrees

The induction budget for an interval reserves a fixed multiple of its
length plus 242. After clipping a tree, the reserved amounts on the
stops and the unused budgets of the free leaves suffice to pay for both
the marks above the stops and the new reserve at the root. Subtrees are
ordered by their number of vertices, so the induction allows equality
of their support intervals.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Tree

open Finset

variable {b : Grid} {T U : Tree b} {A B : Finset ℤ} {s : Config b.volume}
  {loss : Key b → ℝ} {H : ℝ}

def reserve (J : Span) := 6000*(J.len+242)
def allowance (T : Tree b) := tally 2200000 reserve T

lemma allowance_eq (T : Tree b) :
    T.allowance = 2200000*T.free + 6000*(T.stopLength + 242*T.stops) := by
  unfold allowance free stopLength stops
  induction T <;> simp only [tally,reserve] <;> omega

lemma Coded.allowance_le (h : T.Coded) (hv : Visible ∅ T) :
    2922*T.weight + reserve T.span ≤ T.allowance := by
  rw [allowance_eq,weight_eq]
  unfold reserve
  have hh := h.half hv
  have ht := h.free_or_two hv
  omega

def WithinBudget (T : Tree b) (loss : Key b → ℝ) (H : ℝ) :=
  ∀ s, T.cost loss s + H*reserve T.span ≤ 2200000*H*T.weight

/-- All proper subtrees have a budget. The current tree needs one only
when it is itself a stop. -/
def Smaller (A : Finset ℤ) (T : Tree b) (loss : Key b → ℝ) (H : ℝ) :=
  ∀ U : Tree b, U.Valid → U.span.Within T.span →
    (U.nodes < T.nodes ∨ U = T ∧ T.span.cells ⊆ A) → U.WithinBudget loss H

lemma Smaller.child (h : Smaller A T loss H) (hw : U.span.Within T.span)
    (hn : U.nodes < T.nodes) (B : Finset ℤ) : Smaller B U loss H := by
  intro V hv hi hh
  apply h V hv (hi.trans hw)
  rcases hh with hl | ⟨rfl,_⟩
  · exact .inl (hl.trans hn)
  · exact .inl hn

lemma Smaller.at_stop (h : Smaller A T loss H) (hv : T.Valid) (ha : T.span.cells ⊆ A)
    (s : Config b.volume) :
    T.cost loss s + H*T.freeze.allowance ≤ T.freeze.cost loss s + 2200000*H*T.weight := by
  have hp := h T hv ⟨le_rfl,le_rfl⟩ (.inr ⟨rfl,ha⟩) s
  rw [show T.freeze.cost loss s = 0 from by simp [freeze,cost,keys],zero_add]
  exact hp

set_option maxHeartbeats 1200000 in
lemma Valid.compare (h : T.Valid) (hs : Smaller A T loss H) (s : Config b.volume) :
    T.cost loss s + H*(Tree.prune A T).allowance ≤
      (Tree.prune A T).cost loss s + 2200000*H*T.weight := by
  induction h generalizing A s with
  | @leaf k δ hk hδ =>
    rw [Tree.prune]
    split
    next ha => exact hs.at_stop (.leaf hk hδ) ha s
    simp [allowance,tally,weight]
    linarith
  | @comm X Y o hx hy hi hr hc hl ho ihx ihy =>
    rw [Tree.prune]
    split
    next ha => exact hs.at_stop (.comm hx hy hi hr hc hl ho) ha s
    have h₁ := ihx (hs.child (X.span.within_join_left Y.span) (by simp [nodes])
      (A ∪ Y.span.cells)) (Y.endpoint s (!o))
    have h₂ := ihy (hs.child (X.span.within_join_right Y.span) (by simp only [nodes]; omega)
      (A ∪ X.span.cells)) (X.endpoint s o)
    simp only [cost,Tree.keys,prune_endpoint,List.map_append,List.sum_append,
      allowance,tally,weight,Nat.cast_add] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  | @inv0 X J l r hx hm hj ihx =>
    rw [Tree.prune]
    split
    next ha => exact hs.at_stop (.inv0 hx hm hj) ha s
    have h₁ := ihx (hs.child (hm.within hx.span) (by simp [nodes]) A) s
    simp only [cost,Tree.keys,prune_key,List.map_cons,List.sum_cons,allowance,tally,weight] at h₁ ⊢
    linarith only [h₁]
  | @inv1 X Y J l r t hx hm hy ha hj ihx ihy =>
    rw [Tree.prune]
    split
    next he => exact hs.at_stop (.inv1 hx hm hy ha hj) he s
    have h₁ := ihx (hs.child (hm.within hx.span) (by simp [nodes])
      (A ∪ Y.span.cells)) s
    have h₂ := ihy (hs.child ha.inside (by simp only [nodes]; omega)
      (A ∪ X.span.cells)) (X.endpoint s t)
    simp only [cost,Tree.keys,prune_key,prune_endpoint,List.map_cons,List.sum_cons,
      List.map_append,List.sum_append,allowance,tally,weight,Nat.cast_add] at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  | @inv2 X Y Z J l r t u hx hm hy ha hz ha' hj ihx ihy ihz =>
    rw [Tree.prune]
    split
    next he => exact hs.at_stop (.inv2 hx hm hy ha hz ha' hj) he s
    have h₁ := ihx (hs.child (hm.within hx.span) (by simp only [nodes]; omega)
      (A ∪ Y.span.cells ∪ Z.span.cells)) s
    have h₂ := ihy (hs.child ha.inside (by simp only [nodes]; omega)
      (A ∪ X.span.cells ∪ Z.span.cells)) (X.endpoint s t)
    have h₃ := ihz (hs.child ha'.inside (by simp only [nodes]; omega)
      (A ∪ X.span.cells ∪ Y.span.cells)) (X.endpoint s u)
    simp only [cost,Tree.keys,prune_key,prune_endpoint,List.map_cons,List.sum_cons,
      List.map_append,List.sum_append,allowance,tally,weight,Nat.cast_add] at h₁ h₂ h₃ ⊢
    linarith only [h₁,h₂,h₃]

def GroupTested (I : Span) (loss : Key b → ℝ) (H : ℝ) :=
  ∀ J, J.Valid b → J.Within I → ∀ w, 1 ≤ w → ∀ u ∈ tests b J w, (u.map loss).sum ≤ H*w

lemma GroupTested.smaller {I J : Span} (h : GroupTested I loss H) (hw : J.Within I) :
    GroupTested J loss H :=
  fun K hk hi => h K hk (hi.trans hw)

lemma Valid.within_budget_aux (h : T.Valid) (hn : 0 ≤ H) (ht : Tested T.span loss H)
    (hl : GroupTested T.span loss H) (n : ℕ) (hsize : T.nodes < n) :
    T.WithinBudget loss H := by
  induction n generalizing T with
  | zero => omega
  | succ n ih =>
    have hs : Smaller ∅ T loss H := by
      intro U hu hi hp
      rcases hp with hp | ⟨rfl,he⟩
      · exact ih hu (ht.smaller hi) (hl.smaller hi) (by omega)
      · have hh := card_le_card he
        rw [Span.cells_card,card_empty] at hh
        have := hu.span.len_pos
        omega
    intro s
    let V := Tree.prune ∅ T
    have hv : V.Coded := h.prune ∅
    have ha : Visible ∅ V := h.visible ∅
    have he : V.span = T.span := prune_span _ _
    have hi : V.span.Within T.span := he ▸ (show V.span.Within V.span from ⟨le_rfl,le_rfl⟩)
    have hc := hv.cost_bound ha (ht.smaller hi) hn
      (hl _ hv.span hi V.weight hv.weight_pos) s
    have hr := mul_le_mul_of_nonneg_left (show (2922:ℝ)*V.weight + reserve V.span ≤ V.allowance
      by exact_mod_cast hv.allowance_le ha) hn
    rw [he] at hr
    have hb : T.cost loss s + H*V.allowance ≤ V.cost loss s + 2200000*H*T.weight :=
      h.compare hs s
    linarith only [hc,hr,hb]

theorem Valid.cost_le (h : T.Valid) (hn : 0 ≤ H) (ht : Tested T.span loss H)
    (hl : GroupTested T.span loss H) (s : Config b.volume) :
    T.cost loss s ≤ 2200000*H*T.weight :=
  (le_add_of_nonneg_right (mul_nonneg hn (Nat.cast_nonneg _))).trans
    (h.within_budget_aux hn ht hl (T.nodes+1) (Nat.lt_succ_self _) s)

end Mbl.Heisenberg.Rotation.Tree
