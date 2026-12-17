import Kpz.ThermalCurrent.VertexLaurentInsert

/-!
# Exchanging an active insertion with a later average
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)

open ShortRoot

open Kpz.Lax Kpz.Profile.Cut Kpz.Rows.Finite

variable {m n : ℕ}

open Kpz.ThermalTransport.Auxiliary

variable {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot T α)} {i j r : Slot T α}

variable [NeZero d]


lemma Independent.split (h : Independent (A++B) D) : Independent A D ∧ Independent B D :=
  ⟨fun i hi => h i (List.mem_append_left _ hi),fun i hi => h i (List.mem_append_right _ hi)⟩

lemma Independent.append (ha : Independent A D) (hb : Independent B D) :
    Independent (A++B) D := fun i hi => (List.mem_append.mp hi).elim (ha i) (hb i)

lemma Slot.Away.split (h : i.Away (A++B)) : i.Away A ∧ i.Away B :=
  ⟨fun j hj => h j (List.mem_append_left _ hj),fun j hj => h j (List.mem_append_right _ hj)⟩

lemma Phase.swap_factor {B U V D E F X : Mat α}
    (h : U * V * D = D * V * U)
    (hd : Commute B D) (hv : Commute B V) (hu : Commute U E)
    (he : Phase (B*E) (F*X)) :
    Phase (B*U*(V*(D*E))) (D*(V*F)*(X*U)) := by
  have hh := congrArg (· * E) h
  have hx := (he.right U).left (D * V)
  simp only [mul_assoc] at hh hx ⊢
  rw [hh,hd.left_comm,hv.left_comm,hu.eq]
  exact hx

namespace Network

variable (W : Network T) {P J K : List (Slot T α)}

def entry (m : ℕ) (i : Slot T α) (A : List (Slot T α)) :=
  W.sweep m i * auxHom α _ (W.outgoing i A)

def descFactor (m : ℕ) (A B : List (Slot T α)) :=
  (B.map fun i => W.entry m i A).prod

lemma entry_slide (m : ℕ) (hs : Separated (P++A++J++K))
    (hi : i.Away (P++A++J++K))
    (hl : Higher A i.level) (hu : ∀ j ∈ J, Lower A j.level) :
    Phase (W.ascFactor m (P++A) J K * W.entry m i (A++J++K))
      (auxHom α _ (W.outgoing i K) * W.entry m i A * W.ascFactor m (P++i::A) J K) := by
  obtain ⟨hP,hK,hp⟩ := separated_iff.mp hs
  obtain ⟨hA,hJ,hj⟩ := separated_iff.mp hP
  obtain ⟨_,ha,hc⟩ := separated_iff.mp hA
  obtain ⟨hi',hk⟩ := hi.split
  obtain ⟨hi'',hg⟩ := hi'.split
  obtain ⟨hf,hb⟩ := hi''.split
  obtain ⟨he,hd⟩ := hp.split
  have ht := (W.insert_bridge ha hJ hc hj.symm hb hf hg hl hu).map (auxStar α (Cfg d m))
  rw [mul_assoc,← outgoing_append,map_mul,map_mul] at ht
  have hr := W.rows_orthogonal (A:=K) m (W.outgoing i (A++J)) fun j H =>
    W.outgoing_commute ((he.split.2.append hd).symm j H) (hk j H).symm
  rw [ascFactor,entry,outgoing_append,map_mul]
  exact Phase.swap_factor (W.outgoing_pass m hK hk)
    ((W.bridge_outgoing he hd hi'' hg).map _)
    (W.sweep_commute m (W.bridge_commute hi'' hg)).symm hr ht

lemma entry_idle (m : ℕ) (hi : j.Away A) (hc : j.Apart i) : j.Idle (W.entry m i A) := by
  have hh : j.Idle (W.sweep m i) := fun Z =>
    (W.sweep_commute _ (i:=i) (X:=j.put Z) fun Y => (hc Z Y).symm).symm
  exact hh.mul (Slot.Idle.aux (W.outgoing_commute hi hc))

lemma entry_turn {Y : PairM α (Cfg d m)} (hs : Separated (P++A++J++K))
    (hi : i.Away (P++A++J++K)) (hl : Higher A i.level) (hu : ∀ j ∈ J, Lower A j.level)
    (hy : i.Idle Y) (hk : ∀ j ∈ K, j.Idle Y) :
    turnBy (W.entry m i (A++J++K))ᴴ (turnBy (W.ascFactor m (P++A) J K)ᴴ Y) =
      turnBy (W.ascFactor m (P++i::A) J K)ᴴ (turnBy (W.entry m i A)ᴴ Y) := by
  have he := (W.entry_slide m hs hi hl hu).adj.turn Y
  have hb := ((W.outgoing_unit hi.split.2).map (auxStar α (Cfg d m))).adj
  have hc := hb.commute_turn
    (((W.outgoing_unit hi.split.2).map (auxStar α (Cfg d m))).commute_adjoint
      (W.outgoing_idle hy hk))
  simp only [conjTranspose_mul,←turnBy_comp] at he
  change turnBy (auxHom α _ (W.outgoing i K))ᴴ Y = Y at hc
  rw [hc] at he
  exact he

end Network
end Laurent
end Kpz.ThermalCurrent
