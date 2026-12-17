import Kpz.ThermalCurrent.VertexLaurentPeel

/-!
# The correlation of two different split points

The common active suffix and common inactive prefix are both
isometries. Once they have been removed, only the unmatched copies are
traced out.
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


/-- A matrix that only uses the slots in the list can be pulled back
along any simultaneous embedding of them. -/
def Supported (A : List (Slot T α)) (Y : PairM α γ) :=
  ∀ {β : Type} [Fintype β] [DecidableEq β] (f : Emb β α) (B : List (Slot T β)),
    A = B.map (Slot.map f) → ∃ Z : PairM β γ, extendStar _ f Z = Y

variable {X Y : PairM α (Cfg d m)}

lemma trace_whole [Nonempty α] (ha : Separated A) (hd : Separated D)
    (hi : Independent A D) (hl : AtLevel D t)
    (hx : Supported A X) (hy : Supported A Y) :
    paired X (turnBy (W.whole m A D) Y) = paired X ((W.read m t A ^ D.length) Y) := by
  obtain ⟨l,f,hf,hc⟩ := ha.realize
  have hh : Clear f D := fun i h X Z => hc _ (fun j hj J => hi j hj i h J Z) X
  obtain ⟨X',rfl⟩ := hx f _ hf
  obtain ⟨Y',rfl⟩ := hy f _ hf
  rw [hf,W.peel hd hl f hh,←read_map,paired_map]

lemma rows_bridge (hd : Independent D A) (hb : Independent D B) (m : ℕ) :
    Commute (W.rows m D) (auxHom α _ (W.bridge A B)) := by
  refine Commute.list_prod_left _ _ fun Y hY => ?_
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hY
  exact W.sweep_commute m (W.bridge_commute (hd i hi) (hb i hi))

lemma paired_cancel {U : Mat α} (hU : IsUnitary U) (E F X Y : Mat α) :
    paired (turnBy (E*U)ᴴ X) (turnBy (F*U)ᴴ Y) =
      paired X (turnBy (E * Fᴴ) Y) := by
  rw [conjTranspose_mul,conjTranspose_mul,← turnBy_comp,← turnBy_comp,
    paired_same hU,paired_turn,turnBy_comp]

lemma correlation [Nonempty α] (ha : Separated A) (hd : Separated D)
    (hi : Independent A D) (hb : Independent B A) (hc : Independent D B)
    (hl : AtLevel D t) (hx : Supported A X) (hy : Supported A Y) (S : List (Slot T α)) :
    paired (turnBy (W.ascFactor m A (B++D) S)ᴴ X)
      (turnBy (W.ascFactor m A B (D++S))ᴴ Y) =
      paired X ((W.read m t A ^ D.length) Y) := by
  have h₁ : W.ascFactor m A (B++D) S = auxHom α _ (W.bridge A D) *
      W.ascFactor m A B S := by
    rw [ascFactor,bridge_append,map_mul,mul_assoc]
    rfl
  have h₂ : W.ascFactor m A B (D++S) = W.rows m D * W.ascFactor m A B S := by
    rw [ascFactor,rows_append,(W.rows_bridge hi.symm hc m).symm.left_comm]
    rfl
  rw [h₁,h₂,paired_cancel (W.ascFactor_unit _ hb _)]
  exact W.trace_whole ha hd hi hl hx hy

end Network
end Laurent
end Kpz.ThermalCurrent
