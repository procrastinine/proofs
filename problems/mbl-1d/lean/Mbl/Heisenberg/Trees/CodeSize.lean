module

public import Mbl.Heisenberg.Trees.Code

/-!
# A linear bound for the encoding length

Each free leaf or stop specifies only one local string. The extra
geometry at an inverse or commutator uses a bounded number of integers,
whose sizes are controlled by the scale and the distance traveled along
a run of attachments. Combining their costs gives a bound linear in the
weight, uniformly in the number of cells.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Tree

open Packet

variable {b : Grid} {T X Y : Tree b} {I J : Span}

lemma bit_cost (t : Bool) : Nat.log 2 t.toNat = 0 :=
  Nat.log_of_lt (t.toNat_le.trans_lt (by decide))

lemma string_cost (h : I.Valid b) (x : Config b.volume) :
    Nat.log 2 (I.configCode x) ≤ b.B*I.len := by
  have := Nat.log_mono_right (b := 2) (I.configCode_lt h x).le
  rwa [Nat.log_pow (by decide : 1 < 2)] at this

lemma offsets_le (h : I.Meets J) :
    leftOffset I J ≤ J.len ∧ rightOffset I J ≤ J.len := by
  simp only [Span.Meets,Span.len,leftOffset,rightOffset] at *
  omega

lemma log_offsets {r : ℕ} (h : I.Meets J) (hj : J.len ≤ 3*r + 4*R) :
    Nat.log 2 (leftOffset I J) ≤ Nat.log 2 (r+1) + 8 ∧
    Nat.log 2 (rightOffset I J) ≤ Nat.log 2 (r+1) + 8 := by
  have h' : J.len ≤ 128*(r+1) := by unfold R at hj; omega
  exact ⟨log_scaled ((offsets_le h).1.trans h'),log_scaled ((offsets_le h).2.trans h')⟩

lemma within_meets (h : I.Within J) (hi : I.Valid b) : I.Meets J :=
  ⟨hi.2.1.trans h.2,h.1.trans hi.2.1⟩

lemma log_distance (d r : ℕ) :
    Nat.log 2 d ≤ 3*Nat.log 2 (r+1) + 4 + d/(r+1)^3 := by
  have h₁ := log_product (r+1) (r+1)
  have h₂ := log_product ((r+1)^2) (r+1)
  rw [← pow_two] at h₁
  rw [← pow_succ,show 2+1=3 from rfl] at h₂
  have h₃ := (Nat.log_mono_right (b := 2)
    (Nat.lt_mul_div_succ d (show 0 < (r+1)^3 by positivity)).le).trans (log_product _ _)
  have h₄ := Nat.log_le_self 2 (d/(r+1)^3 + 1)
  omega

lemma comm_cost (prev : Span) (hx : X.Coded) (hm : X.span.Meets Y.span) (o : Bool) :
    let I := X.principal
    let d := distance prev I (X.span.join Y.span)
    rowCost [1,o.toNat,I.len,I.residue.toNat,d,leftOffset I X.span,rightOffset I X.span,
      leftOffset Y.span X.span,rightOffset Y.span X.span] ≤
      200 + 20*Nat.log 2 (I.len+1) + d/(I.len+1)^3 := by
  have ho := log_offsets (within_meets hx.principal hx.principal_valid) hx.small
  have ho' := log_offsets (show Y.span.Meets X.span from ⟨hm.2,hm.1⟩) hx.small
  have hr := hx.principal_valid.residue
  have hl := Nat.log_mono_right (b := 2) (show X.principal.len ≤ X.principal.len+1 from Nat.le_succ _)
  have hres := log_scaled (show X.principal.residue.toNat ≤ 128*(X.principal.len+1) by omega)
  have hd := log_distance (distance prev X.principal (X.span.join Y.span)) X.principal.len
  simp only [rowCost,bit_cost,Nat.log_one_right]
  omega

lemma leaf_cost {k : ℤ} (hk : k ∈ b.cells) (δ : Config b.volume) :
    let I := Span.initial b k
    rowCost [0,(k-I.lo).toNat,I.configCode δ] ≤ 200 + 41*b.B := by
  have hs : (Span.initial b k).len ≤ 41 := by
    simp only [Span.initial,Span.len,Span.expand,R]
    omega
  have hδ := (string_cost (Span.initial_valid hk) δ).trans (Nat.mul_le_mul_left b.B hs)
  have hk' := Nat.log_le_self 2 (k-(Span.initial b k).lo).toNat
  have hk₀ : (k-(Span.initial b k).lo).toNat ≤ 20 := by
    simp only [Span.initial,Span.expand,R]
    omega
  simp only [rowCost,Nat.log_zero_right]
  omega

lemma stop_cost (hj : J.Valid b) (hi : I.Valid b) (hin : I.Within J)
    (δ : Config b.volume) (m : Bool) :
    rowCost [5,m.toNat,leftOffset I J,rightOffset I J,J.configCode δ] ≤
      200 + 41*b.B*J.len := by
  have hl := offsets_le (within_meets hin hi)
  have h₁ := (Nat.log_le_self 2 _).trans hl.1
  have h₂ := (Nat.log_le_self 2 _).trans hl.2
  have h₃ := string_cost hj δ
  have h₄ := Nat.le_mul_of_pos_left J.len b.Bpos
  simp only [rowCost,bit_cost,show Nat.log 2 5 = 2 from by decide,mul_assoc]
  omega

set_option maxHeartbeats 800000 in
lemma Coded.record_size_aux (h : T.Coded) (prev : Span) :
    size (record prev T) ≤
      200*T.nodes + 20*T.scales + travel prev T + 41*b.B*T.weight := by
  induction h generalizing prev with
  | @leaf k δ hk =>
    have := leaf_cost hk δ
    simpa [record,size,nodes,scales,travel,weight] using this
  | @stop J P δ m hj _ hp hi =>
    have := stop_cost hj hp hi δ m
    simpa [record,size,nodes,scales,travel,weight] using this
  | @comm X Y o hx _ _ _ hm _ _ ihx ihy =>
    have hh := comm_cost prev hx hm o
    specialize ihx start
    specialize ihy X.principal
    simp only [record,size_cons,size_append,nodes,scales,travel,weight,Nat.mul_add]
    omega
  | @inv0 X J l r hx hm _ ihx =>
    specialize ihx start
    have ho := log_offsets (within_meets (hm.within hx.span) hx.span) hm.width
    simp only [record,size_cons,nodes,scales,travel,weight,rowCost,bit_cost,
      show Nat.log 2 2 = 1 from by decide]
    omega
  | @inv1 X Y J l r t hx hm hy ha _ ihx ihy =>
    specialize ihx start
    specialize ihy start
    have ho := log_offsets (within_meets (hm.within hx.span) hx.span) hm.width
    have ho' := log_offsets (within_meets ha.inside hy.span) hm.width
    simp only [record,size_cons,size_append,nodes,scales,travel,weight,Nat.mul_add,rowCost,
      bit_cost,show Nat.log 2 3 = 1 from by decide]
    omega
  | @inv2 X Y Z J l r t u hx hm hy ha hz ha' _ ihx ihy ihz =>
    specialize ihx start
    specialize ihy start
    specialize ihz start
    have ho := log_offsets (within_meets (hm.within hx.span) hx.span) hm.width
    have ho' := log_offsets (within_meets ha.inside hy.span) hm.width
    have ho'' := log_offsets (within_meets ha'.inside hz.span) hm.width
    simp only [record,size_cons,size_append,nodes,scales,travel,weight,Nat.mul_add,rowCost,
      bit_cost,show Nat.log 2 4 = 2 from by decide]
    omega

theorem Coded.record_size (h : T.Coded) : size (record start T) ≤ 16000*b.B*T.weight := by
  have hc := h.record_size_aux start
  have hn := h.nodes_bound
  have hs := h.scales_bound
  have ht := h.travel_bound
  have hw := Nat.le_mul_of_pos_left T.weight b.Bpos
  rw [mul_assoc] at hc ⊢
  omega

end Mbl.Heisenberg.Rotation.Tree
