module

public import Mbl.Heisenberg.Trees.Packet
public import Mbl.Heisenberg.Trees.Gap

/-!
# Recording scalar terms

We traverse the tree starting at the root. At an inverse, every child
interval is recorded by its two distances from the ends of the parent.
At a commutator we first locate the principal interval, using the scale,
residue and distance from the preceding attachment. Once the inverse has
been located, each endpoint of the other child is either in that inverse
interval or is the corresponding endpoint of the parent. Thus distances
at this vertex only have to describe the shorter interval.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Tree

open Packet

variable {b : Grid} {T U X Y : Tree b} {I J K I' J' : Span}

def leftOffset (I J : Span) := (I.lo - J.lo).toNat
def rightOffset (I J : Span) := (J.hi - I.hi).toNat

lemma offsets_inj (h : I.Within J) (h' : I'.Within J)
    (hl : leftOffset I J = leftOffset I' J) (hr : rightOffset I J = rightOffset I' J) :
    I = I' := by
  unfold Span.Within at h h'
  unfold leftOffset at hl
  unfold rightOffset at hr
  ext <;> omega

lemma outer_inj (h : I.Within J) (h' : I.Within J')
    (hl : leftOffset I J = leftOffset I J') (hr : rightOffset I J = rightOffset I J') :
    J = J' := by
  unfold Span.Within at h h'
  unfold leftOffset at hl
  unfold rightOffset at hr
  ext <;> omega

lemma joined_inj (he : J.join I = J.join I')
    (hl : leftOffset I J = leftOffset I' J) (hr : rightOffset I J = rightOffset I' J) :
    I = I' := by
  simp only [Span.join,Span.mk.injEq] at he
  unfold leftOffset at hl
  unfold rightOffset at hr
  ext <;> omega

lemma principal_inj {prev : Span} (hi : I.Valid b) (hi' : I'.Valid b)
    (hk : I.Within K) (hk' : I'.Within K)
    (hp : prev = start ∨ I.Precedes prev) (hp' : prev = start ∨ I'.Precedes prev)
    (he : I.len = I'.len) (hr : I.residue.toNat = I'.residue.toNat)
    (hd : distance prev I K = distance prev I' K) : I = I' := by
  have hc : I.residue = I'.residue := by
    have := hi.residue.1
    have := hi'.residue.1
    omega
  have ha : anchor prev I K = anchor prev I' K := by simp only [anchor,sameBand,he,hc]
  have h₁ := anchor_ge hi hk hp
  have h₂ := anchor_ge hi' hk' hp'
  have := hi.2.1
  have := hi'.2.1
  unfold distance at hd
  unfold Span.len at he
  ext <;> omega

def record (prev : Span) : Tree b → Code
  | leaf k δ =>
    let J := Span.initial b k
    [[0,(k-J.lo).toNat,J.configCode δ]]
  | comm X Y order =>
    let I := X.principal
    [1,order.toNat,I.len,I.residue.toNat,distance prev I (X.span.join Y.span),
      leftOffset I X.span,rightOffset I X.span,leftOffset Y.span X.span,rightOffset Y.span X.span]
    :: (record start X ++ record I Y)
  | inv0 X J l r =>
    [2,l.toNat,r.toNat,leftOffset X.span J,rightOffset X.span J] :: record start X
  | inv1 X Y J l r t =>
    [3,l.toNat,r.toNat,t.toNat,leftOffset X.span J,rightOffset X.span J,
      leftOffset Y.span J,rightOffset Y.span J] :: (record start X ++ record start Y)
  | inv2 X Y Z J l r t u =>
    [4,l.toNat,r.toNat,t.toNat,u.toNat,leftOffset X.span J,rightOffset X.span J,
      leftOffset Y.span J,rightOffset Y.span J,leftOffset Z.span J,rightOffset Z.span J]
    :: (record start X ++ record start Y ++ record start Z)
  | stop J δ P m =>
    [[5,m.toNat,leftOffset P J,rightOffset P J,J.configCode δ]]

private lemma bool_code {x y : Bool} : x.toNat = y.toNat ↔ x = y := by
  cases x <;> cases y <;> decide

private lemma initial_ge {k : ℤ} (h : k ∈ b.cells) : (Span.initial b k).lo ≤ k := by
  simp only [Span.initial,Span.expand]
  rw [Grid.mem_cells] at h
  omega

lemma Coded.record_comm {prev : Span} {X' Y' : Tree b}
    (hx : X.Coded) (hx' : X'.Coded)
    (hp : prev = start ∨ X.principal.Precedes prev)
    (hp' : prev = start ∨ X'.principal.Precedes prev)
    (hs : X.span.join Y.span = X'.span.join Y'.span)
    (hl : X.principal.len = X'.principal.len)
    (hr : X.principal.residue.toNat = X'.principal.residue.toNat)
    (hd : distance prev X.principal (X.span.join Y.span) =
      distance prev X'.principal (X'.span.join Y'.span))
    (h₁ : leftOffset X.principal X.span = leftOffset X'.principal X'.span)
    (h₂ : rightOffset X.principal X.span = rightOffset X'.principal X'.span)
    (h₃ : leftOffset Y.span X.span = leftOffset Y'.span X'.span)
    (h₄ : rightOffset Y.span X.span = rightOffset Y'.span X'.span) :
    X.span = X'.span ∧ Y.span = Y'.span := by
  have hp₁ := hx.principal.trans (X.span.within_join_left Y.span)
  have hp₂ := hx'.principal.trans (X'.span.within_join_left Y'.span)
  rw [hs] at hp₁ hd
  have he := principal_inj hx.principal_valid hx'.principal_valid hp₁ hp₂ hp hp' hl hr hd
  have hin := hx.principal
  rw [he] at hin h₁ h₂
  have hj := outer_inj hin hx'.principal h₁ h₂
  rw [hj] at hs h₃ h₄
  exact ⟨hj,joined_inj hs h₃ h₄⟩

set_option maxHeartbeats 1000000 in
lemma Coded.prefix (h : T.Coded) (h' : U.Coded) {prev : Span}
    (hp : prev = start ∨ T.step.Precedes prev) (hp' : prev = start ∨ U.step.Precedes prev)
    (hs : T.span = U.span) {L L' : Code}
    (he : record prev T ++ L = record prev U ++ L') : T = U ∧ L = L' := by
  induction h generalizing U prev L L' with
  | @leaf k δ hk hδ =>
    cases h' <;> simp [record] at he
    case leaf k' δ' hk' hδ' =>
      change Span.initial b k = Span.initial b k' at hs
      obtain ⟨⟨hc,hd⟩,rfl⟩ := he
      have hk₀ := initial_ge hk
      have hk₁ := initial_ge hk'
      rw [hs] at hc hk₀
      have hf : k = k' := by omega
      subst k'
      rw [Span.active_inj hδ hδ' hd]
      exact ⟨rfl,rfl⟩
  | @stop J P δ m hj hδ hpj hpi _ =>
    cases h' <;> simp [record,bool_code] at he
    case stop J' P' δ' m' _ hδ' _ hpi' _ =>
      change J = J' at hs
      cases hs
      obtain ⟨⟨rfl,h₁,h₂,h₃⟩,rfl⟩ := he
      rw [offsets_inj hpi hpi' h₁ h₂,Span.active_inj hδ hδ' h₃]
      exact ⟨rfl,rfl⟩
  | @comm X Y o hx _ _ _ _ _ ho ihx ihy =>
    cases h' <;> simp [record,bool_code] at he
    case comm X' Y' o' hx' hy' _ _ _ _ ho' =>
      obtain ⟨⟨rfl,hl,hr,hd,h₁,h₂,h₃,h₄⟩,ht⟩ := he
      obtain ⟨hsx,hsy⟩ := Coded.record_comm (X := X) (Y := Y) (X' := X') (Y' := Y')
        hx hx' hp hp' hs hl hr hd h₁ h₂ h₃ h₄
      obtain ⟨rfl,ht'⟩ := ihx hx' (.inl rfl) (.inl rfl) hsx ht
      obtain ⟨rfl,rfl⟩ := ihy hy' (.inr ho) (.inr ho') hsy ht'
      exact ⟨rfl,rfl⟩
  | @inv0 X J l r hx hm _ ihx =>
    cases h' <;> simp [record,bool_code] at he
    case inv0 X' J' l' r' hx' hm' _ =>
      change J = J' at hs
      cases hs
      obtain ⟨⟨rfl,rfl,h₁,h₂⟩,ht⟩ := he
      have hsx := offsets_inj (hm.within hx.span) (hm'.within hx'.span) h₁ h₂
      obtain ⟨rfl,rfl⟩ := ihx hx' (.inl rfl) (.inl rfl) hsx ht
      exact ⟨rfl,rfl⟩
  | @inv1 X Y J l r t hx hm _ ha _ ihx ihy =>
    cases h' <;> simp [record,bool_code] at he
    case inv1 X' Y' J' l' r' t' hx' hm' hy' ha' _ =>
      change J = J' at hs
      cases hs
      obtain ⟨⟨rfl,rfl,rfl,h₁,h₂,h₃,h₄⟩,ht⟩ := he
      have hsx := offsets_inj (hm.within hx.span) (hm'.within hx'.span) h₁ h₂
      have hsy := offsets_inj ha.inside ha'.inside h₃ h₄
      obtain ⟨rfl,ht'⟩ := ihx hx' (.inl rfl) (.inl rfl) hsx ht
      obtain ⟨rfl,rfl⟩ := ihy hy' (.inl rfl) (.inl rfl) hsy ht'
      exact ⟨rfl,rfl⟩
  | @inv2 X Y Z J l r t u hx hm _ ha _ hb _ ihx ihy ihz =>
    cases h' <;> simp [record,bool_code] at he
    case inv2 X' Y' Z' J' l' r' t' u' hx' hm' hy' ha' hz' hb' _ =>
      change J = J' at hs
      cases hs
      obtain ⟨⟨rfl,rfl,rfl,rfl,h₁,h₂,h₃,h₄,h₅,h₆⟩,ht⟩ := he
      have hsx := offsets_inj (hm.within hx.span) (hm'.within hx'.span) h₁ h₂
      have hsy := offsets_inj ha.inside ha'.inside h₃ h₄
      have hsz := offsets_inj hb.inside hb'.inside h₅ h₆
      obtain ⟨rfl,ht'⟩ := ihx hx' (.inl rfl) (.inl rfl) hsx ht
      obtain ⟨rfl,ht''⟩ := ihy hy' (.inl rfl) (.inl rfl) hsy ht'
      obtain ⟨rfl,rfl⟩ := ihz hz' (.inl rfl) (.inl rfl) hsz ht''
      exact ⟨rfl,rfl⟩

theorem Coded.record_inj (h : T.Coded) (h' : U.Coded) (hs : T.span = U.span)
    (he : record start T = record start U) : T = U :=
  (h.prefix h' (.inl rfl) (.inl rfl) hs (L := []) (L' := []) (by rw [he])).1

end Mbl.Heisenberg.Rotation.Tree
