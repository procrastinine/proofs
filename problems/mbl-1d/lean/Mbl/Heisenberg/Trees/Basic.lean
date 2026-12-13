module

public import Mbl.Heisenberg.Trees.Syntax
public import Mbl.Heisenberg.Rotation.Keys

/-!
# Support and size of scalar terms

The inverse can add a collar of at most 4R cells. Every inverse except
possibly the root is paired with a binary commutator. This lets us pay for
all collars with a fixed charge per leaf.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset

variable {b : Grid} {I J K : Span}

lemma Span.Within.length (h : I.Within J) : I.len ≤ J.len := by
  rw [← cells_card, ← cells_card]
  exact card_le_card h.cells_subset

lemma Span.Valid.between (hI : I.Valid b) (hK : K.Valid b)
    (hi : I.Within J) (hk : J.Within K) : J.Valid b := by
  simp only [Valid, Within] at *
  omega

lemma Span.Meets.cells (h : I.Meets J) : (I.join J).cells = I.cells ∪ J.cells := by
  ext i
  simp only [mem_cells, join, mem_union, Meets] at *
  omega

lemma Span.Meets.length (h : I.Meets J) : (I.join J).len ≤ I.len + J.len := by
  rw [← cells_card, h.cells, ← cells_card, ← cells_card]
  exact card_union_le _ _

lemma Span.base_length (b : Grid) (I : Span) : (I.base b).len ≤ I.len + 4*R := by
  simp only [len,base,expand]
  omega

lemma Span.Precedes.le (h : I.Precedes J) : I.len ≤ J.len := by
  rcases h with h | h
  · exact h.le
  · exact h.1.le

lemma active_xor (x y : Config b.volume) :
    active b (xor x y) ⊆ active b x ∪ active b y := by
  intro i hi
  obtain ⟨k,hk,rfl⟩ := mem_active.mp hi
  by_cases h : x k = true
  · exact mem_union_left _ (mem_active.mpr ⟨k,h,rfl⟩)
  · have hz : x k = false := by simpa using h
    exact mem_union_right _ (mem_active.mpr ⟨k,by simpa [xor,hz] using hk,rfl⟩)

namespace Tree

variable {X Y Z T : Tree b} {l r t u o : Bool}

lemma Main.in_corner (h : X.Main J l r) (hx : X.span.Valid b) :
    X.span.Within (J.corner l r) :=
  (hx.within_expand (2*R)).trans h.inside

lemma Main.within (h : X.Main J l r) (hx : X.span.Valid b) : X.span.Within J :=
  (h.in_corner hx).trans (J.corner_within l r)

lemma Main.valid (h : X.Main J l r) (hx : X.span.Valid b) : J.Valid b :=
  hx.between (hx.expand _) (h.within hx) h.outside

lemma Main.corner_valid (h : X.Main J l r) (hx : X.span.Valid b) :
    (J.corner l r).Valid b :=
  hx.between (h.valid hx) (h.in_corner hx) (J.corner_within l r)

lemma Main.width (h : X.Main J l r) : J.len ≤ 3*X.span.len + 4*R := by
  have ho := h.outside
  simp only [Span.Within,Span.outer,Span.expand] at ho
  unfold Span.len at *
  omega

lemma Valid.span (h : T.Valid) : T.span.Valid b := by
  induction h with
  | leaf hk => exact Span.initial_valid hk
  | comm _ _ _ _ _ _ _ hx hy => exact hx.join hy
  | inv0 _ hm _ hx | inv1 _ hm _ _ _ hx _ | inv2 _ hm _ _ _ _ _ hx _ _ =>
    exact hm.valid hx

lemma Valid.supported (h : T.Valid) : active b T.shift ⊆ T.span.cells := by
  induction h with
  | leaf _ hδ => exact hδ
  | @comm X Y _ _ _ _ _ _ _ _ hx hy =>
    exact (active_xor X.shift Y.shift).trans (union_subset
      (hx.trans (X.span.within_join_left Y.span).cells_subset)
      (hy.trans (X.span.within_join_right Y.span).cells_subset))
  | inv0 hX hm _ hx | inv1 hX hm _ _ _ hx _ | inv2 hX hm _ _ _ _ _ hx _ _ =>
    exact hx.trans (hm.within hX.span).cells_subset

lemma Contact.meets (hc : X.Contact Y) (hx : X.Valid) (hy : Y.Valid) :
    X.span.Meets Y.span := by
  rcases hc with ⟨i,hi,hi'⟩ | ⟨i,hi,hi'⟩
  · have h := Span.mem_cells.mp (hx.supported hi)
    have h' := Span.mem_cells.mp hi'
    unfold Span.Meets
    omega
  · have h := Span.mem_cells.mp (hy.supported hi)
    have h' := Span.mem_cells.mp hi'
    unfold Span.Meets
    omega

lemma Valid.principal (h : T.Valid) : T.principal.Within T.span := by
  cases h with
  | leaf | comm => exact ⟨le_rfl, le_rfl⟩
  | inv0 hx hm | inv1 hx hm | inv2 hx hm => exact hm.within hx.span

lemma Valid.principal_valid (h : T.Valid) : T.principal.Valid b := by
  cases h with
  | leaf hk => exact Span.initial_valid hk
  | comm hx hy => exact hx.span.join hy.span
  | inv0 hx | inv1 hx | inv2 hx => exact hx.span

lemma Valid.step_le (h : T.Valid) : T.step.len ≤ T.span.len := by
  cases h with
  | @comm X Y _ _ _ _ _ _ hlen => exact hlen.trans (X.span.within_join_right Y.span).length
  | _ => exact Nat.zero_le _

lemma Valid.weight_pos (h : T.Valid) : 1 ≤ T.weight := by
  induction h <;> simp only [weight] <;> omega

lemma Main.key_valid (h : X.Main J l r) (hx : X.Valid) (s : Config b.volume) :
    (X.key J l r s).Valid :=
  Key.transition_valid hx.span (h.corner_valid hx.span) h.inside
    ((J.corner_within l r).trans h.outside) h.change hx.supported s

lemma Main.change_eq (h : X.Main J l r) (hx : X.Valid) (s : Config b.volume) :
    (X.key J l r s).change = active b X.shift :=
  Key.transition_change (hx.supported.trans (h.in_corner hx.span).cells_subset) _ _

/-- A tree with some subtrees replaced by stops.  At a stopped input we
only need the support and size conditions on its label, so the language
also admits labels not attained by any scalar term. -/
inductive Coded : Tree b → Prop where
  | leaf {k : ℤ} {δ : Config b.volume}
      (hk : k ∈ b.cells) (hδ : active b δ ⊆ (Span.initial b k).cells) :
      Coded (leaf k δ)
  | stop {J P : Span} {δ : Config b.volume} {m : Bool}
      (hj : J.Valid b) (hδ : active b δ ⊆ J.cells) (hp : P.Valid b)
      (hi : P.Within J) (hw : J.len ≤ 3*P.len + 4*R) :
      Coded (stop J δ P m)
  | comm {X Y : Tree b} {order : Bool}
      (hX : Coded X) (hY : Coded Y)
      (hInv : X.isInv = true) (hReg : Y.isInv = false)
      (hMeet : X.span.Meets Y.span) (hLen : X.principal.len ≤ Y.span.len)
      (hOrd : Y.step.Precedes X.principal) : Coded (comm X Y order)
  | inv0 {X : Tree b} {J : Span} {l r : Bool}
      (hX : Coded X) (hMain : X.Main J l r)
      (hJ : J = X.span.base b) : Coded (inv0 X J l r)
  | inv1 {X Y : Tree b} {J : Span} {l r t : Bool}
      (hX : Coded X) (hMain : X.Main J l r)
      (hY : Coded Y) (ha : Y.Aux X J)
      (hJ : J.cells ⊆ (X.span.base b).cells ∪ Y.span.cells) :
      Coded (inv1 X Y J l r t)
  | inv2 {X Y Z : Tree b} {J : Span} {l r t u : Bool}
      (hX : Coded X) (hMain : X.Main J l r)
      (hY : Coded Y) (ha : Y.Aux X J) (hZ : Coded Z) (ha' : Z.Aux X J)
      (hJ : J.cells ⊆ (X.span.base b).cells ∪ Y.span.cells ∪ Z.span.cells) :
      Coded (inv2 X Y Z J l r t u)

lemma Valid.coded (h : T.Valid) : T.Coded := by
  induction h with
  | leaf hk hδ => exact .leaf hk hδ
  | comm hx hy hi hr hc hl ho ihx ihy => exact .comm ihx ihy hi hr (hc.meets hx hy) hl ho
  | inv0 _ hm hj ihx => exact .inv0 ihx hm hj
  | inv1 _ hm _ ha hj ihx ihy => exact .inv1 ihx hm ihy ha hj
  | inv2 _ hm _ ha _ ha' hj ihx ihy ihz => exact .inv2 ihx hm ihy ha ihz ha' hj

lemma Coded.width_aux (h : T.Coded) :
    T.span.len + (if T.isInv then 0 else 4*R) ≤ (6*R+1)*T.weight := by
  induction h with
  | @leaf k δ _ _ =>
    simp [Tree.span,Span.initial,Span.expand,Span.len,Tree.weight,Tree.isInv,R]
    omega
  | @stop J P δ m hj =>
    have := hj.len_pos
    simp [Tree.span,Tree.weight,Tree.isInv,R]
    cases m <;> simp <;> omega
  | comm _ _ hi hr hc _ _ ihx ihy =>
    simp [hi,hr,R] at ihx ihy
    simp [Tree.span,Tree.weight,Tree.isInv,R]
    have := hc.length
    omega
  | @inv0 X J l r _ hm hj ihx =>
    have h := Span.base_length b X.span
    unfold R at h
    simp [hm.regular,R] at ihx
    simp [Tree.span,Tree.weight,Tree.isInv,R,hj]
    omega
  | @inv1 X Y J l r t _ hm _ ha hj ihx ihy =>
    have h := Span.base_length b X.span
    unfold R at h
    have h' := (card_le_card hj).trans (card_union_le _ _)
    simp only [Span.cells_card] at h'
    simp [hm.regular,ha.regular,R] at ihx ihy
    simp [Tree.span,Tree.weight,Tree.isInv,R]
    omega
  | @inv2 X Y Z J l r t u _ hm _ ha _ ha' hj ihx ihy ihz =>
    have h := Span.base_length b X.span
    unfold R at h
    have h' := ((card_le_card hj).trans (card_union_le _ _)).trans
      (Nat.add_le_add_right (card_union_le _ _) _)
    simp only [Span.cells_card] at h'
    simp [hm.regular,ha.regular,ha'.regular,R] at ihx ihy ihz
    simp [Tree.span,Tree.weight,Tree.isInv,R]
    omega

theorem Coded.width (h : T.Coded) : T.span.len ≤ (6*R+1)*T.weight :=
  (Nat.le_add_right _ _).trans h.width_aux

theorem Valid.width (h : T.Valid) : T.span.len ≤ (6*R+1)*T.weight := h.coded.width

lemma Valid.keys (h : T.Valid) (s : Config b.volume) {g : Key b} (hg : g ∈ T.keys s) :
    g.Valid ∧ g.span.Within T.span := by
  induction h generalizing s with
  | leaf => simp [Tree.keys] at hg
  | @comm X Y order _ _ _ _ _ _ _ ihx ihy =>
    rcases List.mem_append.mp hg with h | h
    · obtain ⟨hv,hw⟩ := ihx (Y.endpoint s (!order)) h
      exact ⟨hv,hw.trans (X.span.within_join_left Y.span)⟩
    · obtain ⟨hv,hw⟩ := ihy (X.endpoint s order) h
      exact ⟨hv,hw.trans (X.span.within_join_right Y.span)⟩
  | @inv0 X J l r hx hm _ ihx =>
    simp only [Tree.keys,List.mem_cons] at hg
    rcases hg with rfl | h
    · exact ⟨hm.key_valid hx s,J.corner_within l r⟩
    · obtain ⟨hv,hw⟩ := ihx s h
      exact ⟨hv,hw.trans (hm.within hx.span)⟩
  | @inv1 X Y J l r t hx hm _ ha _ ihx ihy =>
    simp only [Tree.keys,List.mem_cons,List.mem_append] at hg
    rcases hg with rfl | h | h
    · exact ⟨hm.key_valid hx s,J.corner_within l r⟩
    · obtain ⟨hv,hw⟩ := ihx s h
      exact ⟨hv,hw.trans (hm.within hx.span)⟩
    · obtain ⟨hv,hw⟩ := ihy (X.endpoint s t) h
      exact ⟨hv,hw.trans ha.inside⟩
  | @inv2 X Y Z J l r t u hx hm _ ha _ ha' _ ihx ihy ihz =>
    simp only [Tree.keys,List.mem_cons,List.mem_append] at hg
    rcases hg with rfl | (h|h) | h
    · exact ⟨hm.key_valid hx s,J.corner_within l r⟩
    · obtain ⟨hv,hw⟩ := ihx s h
      exact ⟨hv,hw.trans (hm.within hx.span)⟩
    · obtain ⟨hv,hw⟩ := ihy (X.endpoint s t) h
      exact ⟨hv,hw.trans ha.inside⟩
    · obtain ⟨hv,hw⟩ := ihz (X.endpoint s u) h
      exact ⟨hv,hw.trans ha'.inside⟩

end Tree
end Mbl.Heisenberg.Rotation
