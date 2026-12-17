import Kpz.ThermalCurrent.VertexLaurentResolved

/-!
# Appending several registers of one level

A block is split into an unused prefix and an active suffix. All
crossings in the prefix involve only the old list, even when several
new copies have the same level.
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

namespace Network

variable (W : Network T)


def bridge (A B : List (Slot T α)) : Mat α :=
  (B.reverse.map (W.incoming A)).prod

lemma bridge_append : W.bridge A (B++D) = W.bridge A D * W.bridge A B := by
  rw [bridge,List.reverse_append,List.map_append,List.prod_append]
  rfl

lemma bridge_cons : W.bridge A (i::B) = W.bridge A B * W.incoming A i := by
  simp only [bridge,List.reverse_cons,List.map_append,List.prod_append,
    List.map_singleton,List.prod_singleton]

lemma bridge_unit (hi : Independent B A) : IsUnitary (W.bridge A B) :=
  IsUnitary.prod B.reverse _ (fun i h => W.incoming_unit (hi i (List.mem_reverse.mp h)))

lemma bridge_map (f : Emb α β) (A B : List (Slot T α)) :
    f (W.bridge A B) = W.bridge (A.map (Slot.map f)) (B.map (Slot.map f)) := by
  simp only [bridge,map_list_prod,← List.map_reverse,List.map_map,Function.comp_def,incoming_map]

def ascFactor (m : ℕ) (A P S : List (Slot T α)) : PairM α (Cfg d m) :=
  auxHom α _ (W.bridge A P) * W.rows m S

lemma ascFactor_unit (m : ℕ) (hi : Independent B A) (D : List (Slot T α)) :
    IsUnitary (W.ascFactor m A B D) :=
  ((W.bridge_unit hi).map (auxStar _ _)).mul (W.rows_unit _ _)

lemma ascFactor_map (f : Emb α β) (A B D : List (Slot T α)) (m : ℕ) :
    extendStar (Cfg d m) f (W.ascFactor m A B D) =
      W.ascFactor m (A.map (Slot.map f)) (B.map (Slot.map f)) (D.map (Slot.map f)) := by
  rw [ascFactor,map_mul,extendStar_aux,bridge_map,rows_map]
  rfl

namespace Resolved

variable {W} {L R : List (Slot T α)} {H : PairM α (Cfg d m)}

lemma inactive (hr : W.Resolved A H L R) (hA : Separated (A++B))
    (hl : ∀ i ∈ B, Lower A i.level) :
    W.Resolved (A++B) (H * auxHom α _ (W.bridge A B)) (B++L) R := by
  induction B with
  | nil =>
    simpa only [List.append_nil,List.nil_append,bridge,List.reverse_nil,List.map_nil,
      List.prod_nil,map_one,mul_one] using hr
  | cons i B ih =>
    obtain ⟨ha,hb,hc⟩ := separated_iff.mp hA
    obtain ⟨hf,hg⟩ := List.pairwise_cons.mp hb
    have hd : Independent B A := fun j hj => hc.symm j (List.mem_cons_of_mem _ hj)
    have hh := ih (separated_iff.mpr ⟨ha,hg,hd.symm⟩)
      (fun j hj => hl j (List.mem_cons_of_mem _ hj))
    rw [bridge_cons,map_mul,←mul_assoc]
    exact hh.unused ha (hc.symm i (by simp)) hd hf (hl i (by simp))

lemma rows (hr : W.Resolved A H L R) (hA : Separated (A++B)) :
    W.Resolved (A++B) (H * W.rows m B) L (R++B) := by
  induction B using List.reverseRecOn with
  | nil => simpa only [List.append_nil,Network.rows,List.map_nil,List.prod_nil,mul_one] using hr
  | append_singleton B i ih =>
    rw [← List.append_assoc] at hA
    obtain ⟨ha,_,hc⟩ := separated_iff.mp hA
    rw [← List.append_assoc,← List.append_assoc,rows_append,←mul_assoc]
    have he : W.rows m [i] = W.sweep m i := List.prod_singleton
    rw [he]
    exact (ih ha).active (hc.symm i (by simp))

lemma layer (hr : W.Resolved A H L R) (hA : Separated (A++B++D))
    (hl : ∀ i ∈ B, Lower A i.level) :
    W.Resolved (A++B++D) (H * W.ascFactor m A B D) (B++L) (R++D) := by
  rw [ascFactor,← mul_assoc]
  exact (hr.inactive (separated_iff.mp hA).1 hl).rows hA

end Resolved

end Network
end Laurent
end Kpz.ThermalCurrent
