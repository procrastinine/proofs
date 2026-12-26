import Kpz.ThermalCurrent.VertexLaurentCoherent
import Kpz.ThermalCells.HierarchyTrain

/-!
# The canonical endpoints of a single auxiliary row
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

variable [NeZero d] {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot (T.rows Q) α)} {i j r : Slot (T.rows Q) α}


namespace Network

variable {W : Network (T.rows Q)}

open Dressing Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalTransport Kpz.Setting

variable {c : Flows} [NeZero m] {η : Bond (d^m)} {R : Gate α (d^m)} {S : Gate β (d^m)}
    {U : Train η R} {U₁ : Train η S}


lemma cell_incoming {Y : Gate α d} {K : ℝ → PairM α (Fin d)} [Nonempty α]
    (hk : Intertwines Q Y K) (hw : width c + 1 ≤ m) :
    ∃ U : Train (Q.cellEnergy hw) (cellGate Y m),
      U.B = ‖endpointTangent Q Y K m c‖ ∧ U.FixedEnds ∧
      ∀ n, U.C n false = thA (endSite false n) (start Q K m c) := by
  let D := endpointTangent Q Y K m c
  obtain ⟨U,hU,hc⟩ := (hk.relation (Nat.le_of_succ_le hw)).train_data
    (η:=Q.cellEnergy hw) rfl
  let F := (cellGate Y m).R
  let E : Bool → PairM α (Fin (d^m)) := fun b =>
    Train.herm (Complex.I • (if b then D*Fᴴ else Fᴴ*D))
  have hE (n b) : U.C n b = thA (endSite b n) (E b) := by
    rw [hc]
    simp only [E,D,F,Train.herm,map_smul,map_add,thA_conjTranspose]
  refine ⟨U,hU,⟨E,hE⟩,fun n => ?_⟩
  rw [hE]
  have hu : Fᴴ * F = 1 := (cellGate Y m).unit_left
  have hd : D = (-Complex.I) • (F * encodeRegister α d m (endCorrection Q K m c)) := rfl
  simp only [E,Bool.false_eq_true,ite_false]
  rw [hd,Matrix.mul_smul,←Matrix.mul_assoc,hu,Matrix.one_mul,smul_smul,mul_neg,
    Complex.I_mul_I,neg_neg,one_smul]
  rfl

def bare {C : ℝ} (F : RowFamily V C) (s : ℕ) : Slot F (F.Carrier s) := ⟨s,StarAlgHom.id _ _⟩

lemma probe_bare (W : Network (T.rows Q)) (s : ℕ) :
    W.probeList [bare (T.rows Q) s] = W.probeGate s := by
  rw [probeList_single]
  rfl

lemma coherent_single (W : Network (T.rows Q)) (s : ℕ) (hw : width c + 1 ≤ m) :
    ∃ U : Train (Q.cellEnergy hw) (cellGate (((T.rows Q).register s).gate (W.u*s)) m),
      U.B = ‖endpointTangent Q (((T.rows Q).register s).gate (W.u*s)) (W.probeGate s) m c‖ ∧
      W.Coherent [bare (T.rows Q) s] c U := by
  obtain ⟨U,hU,hf,hE⟩ := cell_incoming (W.probeGate_cross s) hw
  refine ⟨U,hU,Nat.le_of_succ_le hw,List.pairwise_singleton _ _,hf,?_,?_⟩
  · rw [blockGate_single]
    rfl
  · intro n
    rw [hE,edge,probe_bare]

end Network
end Laurent
end Kpz.ThermalCurrent
