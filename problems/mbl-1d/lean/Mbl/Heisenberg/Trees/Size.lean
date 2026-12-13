module

public import Mbl.Heisenberg.Trees.Config

/-!
# Counting vertices and marks

The weight of a pruned tree counts one unit per free leaf and one unit
per cell at a stop. A binary commutator accounts for one inverse, so
both the number of vertices and the number of marks are controlled by
this weight.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Tree

open Finset

variable {b : Grid} {X Y T : Tree b}

def nodes : Tree b → ℕ
  | leaf .. | stop .. => 1
  | comm X Y _ | inv1 X Y .. => X.nodes + Y.nodes + 1
  | inv0 X .. => X.nodes + 1
  | inv2 X Y Z .. => X.nodes + Y.nodes + Z.nodes + 1

lemma Coded.span (h : T.Coded) : T.span.Valid b := by
  induction h with
  | leaf hk => exact Span.initial_valid hk
  | stop hj => exact hj
  | comm _ _ _ _ _ _ _ hx hy => exact hx.join hy
  | inv0 _ hm _ hx | inv1 _ hm _ _ _ hx _ | inv2 _ hm _ _ _ _ _ hx _ _ =>
    exact hm.valid hx

lemma Coded.principal (h : T.Coded) : T.principal.Within T.span := by
  cases h with
  | leaf | comm => exact ⟨le_rfl,le_rfl⟩
  | stop _ _ _ hi => exact hi
  | inv0 hx hm | inv1 hx hm | inv2 hx hm => exact hm.within hx.span

lemma Coded.principal_valid (h : T.Coded) : T.principal.Valid b := by
  cases h with
  | leaf hk => exact Span.initial_valid hk
  | comm hx hy => exact hx.span.join hy.span
  | stop _ _ hp => exact hp
  | inv0 hx | inv1 hx | inv2 hx => exact hx.span

lemma Coded.small (h : T.Coded) : T.span.len ≤ 3*T.principal.len + 4*R := by
  cases h with
  | leaf | comm => simp only [Tree.principal]; omega
  | stop _ _ _ _ hw => exact hw
  | inv0 _ hm | inv1 _ hm | inv2 _ hm => exact hm.width

lemma Coded.step_le (h : T.Coded) : T.step.len ≤ T.span.len := by
  cases h with
  | @comm X Y _ _ _ _ _ _ hlen => exact hlen.trans (X.span.within_join_right Y.span).length
  | _ => exact Nat.zero_le _

lemma Coded.weight_pos (h : T.Coded) : 1 ≤ T.weight := by
  have := h.span.len_pos
  have := h.width
  unfold R at this
  omega

lemma Coded.nodes_aux (h : T.Coded) :
    T.nodes + (if T.isInv then 1 else 2) ≤ 3*T.weight := by
  induction h with
  | leaf => simp [nodes,isInv,weight]
  | @stop J P δ m hj =>
    have := hj.len_pos
    cases m <;> simp [nodes,isInv,weight] <;> omega
  | comm _ _ hi hr _ _ _ ihx ihy =>
    simp [hi,hr] at ihx ihy
    simp [nodes,isInv,weight]
    omega
  | inv0 _ hm _ ihx =>
    simp [hm.regular] at ihx
    simp [nodes,isInv,weight]
    omega
  | inv1 _ hm _ ha _ ihx ihy =>
    simp [hm.regular,ha.regular] at ihx ihy
    simp [nodes,isInv,weight]
    omega
  | inv2 _ hm _ ha _ ha' _ ihx ihy ihz =>
    simp [hm.regular,ha.regular,ha'.regular] at ihx ihy ihz
    simp [nodes,isInv,weight]
    omega

theorem Coded.nodes_bound (h : T.Coded) : T.nodes ≤ 3*T.weight :=
  (Nat.le_add_right _ _).trans h.nodes_aux

theorem Valid.nodes_bound (h : T.Valid) : T.nodes ≤ 3*T.weight := h.coded.nodes_bound

lemma Coded.marks_aux (h : T.Coded) (s : Config b.volume) :
    (T.keys s).length + (if T.isInv then 0 else 1) ≤ T.weight := by
  induction h generalizing s with
  | leaf => simp [keys,isInv,weight]
  | @stop J P δ m hj =>
    have := hj.len_pos
    cases m <;> simp [keys,isInv,weight]; omega
  | @comm X Y o _ _ hi hr _ _ _ ihx ihy =>
    specialize ihx (Y.endpoint s (!o))
    specialize ihy (X.endpoint s o)
    simp [hi,hr] at ihx ihy
    simp [keys,isInv,weight]
    omega
  | inv0 _ hm _ ihx =>
    specialize ihx s
    simp [hm.regular] at ihx
    simpa [keys,isInv,weight] using ihx
  | @inv1 X Y J l r t _ hm _ ha _ ihx ihy =>
    specialize ihx s
    specialize ihy (X.endpoint s t)
    simp [hm.regular,ha.regular] at ihx ihy
    simp [keys,isInv,weight]
    omega
  | @inv2 X Y Z J l r t u _ hm _ ha _ ha' _ ihx ihy ihz =>
    specialize ihx s
    specialize ihy (X.endpoint s t)
    specialize ihz (X.endpoint s u)
    simp [hm.regular,ha.regular,ha'.regular] at ihx ihy ihz
    simp [keys,isInv,weight]
    omega

theorem Coded.marks (h : T.Coded) (s : Config b.volume) :
    (T.keys s).length ≤ T.weight := (Nat.le_add_right _ _).trans (h.marks_aux s)

end Mbl.Heisenberg.Rotation.Tree
