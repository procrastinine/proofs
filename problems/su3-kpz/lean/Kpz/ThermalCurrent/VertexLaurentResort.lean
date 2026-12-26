import Kpz.ThermalCurrent.VertexLaurentShuffle

/-!
# Sorting the written order by a single register conjugation
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.Operator Kronecker ComplexConjugate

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

variable (W : Network (T.rows Q))

open Dressing Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalTransport

variable {c : Flows} [NeZero m]


lemma extendStar_turn {U : Mat α} (hu : IsUnitary U) (Y : PairM α β) :
    extendStar β (turnHom U hu.left) Y = turnBy (auxHom α β U) Y := by
  have hv : IsUnitary (auxHom α β U) := hu.map (auxStar _ _)
  refine algHom_ext_kron (extendStar _ (turnHom _ hu.left)).toAlgHom
    (turnHom _ hv.left).toAlgHom ?_ ?_ Y
  · intro X
    change extendStar _ _ _ = turnBy (auxHom α β U) _
    rw [extendStar_aux]
    change auxHom α β (turnBy U X) = _
    rw [turnBy,turnBy,map_mul,map_mul,conjTranspose_auxHom]
  · intro X
    change extendStar _ _ _ = turnBy (auxHom α β U) _
    rw [extendStar_site]
    exact (hv.commute_turn (Mixed.comm_pair U X)).symm

def resort (W : Network (T.rows Q)) (hs : Separated (B++A)) : Emb α α :=
  turnHom (W.shuffle B A)ᴴ (W.shuffle_unit (separated_iff.mp hs).2.2).adj.left

lemma resort_turn (hs : Separated (B++A)) (Y : PairM α β) :
    extendStar β (W.resort hs) Y = turnBy (auxHom α β (W.shuffle B A))ᴴ Y := by
  rw [resort,extendStar_turn (W.shuffle_unit (separated_iff.mp hs).2.2).adj,conjTranspose_auxHom]

lemma resort_apply (hs : Separated (B++A)) {X Y : PairM α β}
    (hh : SemiconjBy (auxHom α β (W.shuffle B A)) X Y) :
    extendStar β (W.resort hs) Y = X := by
  have hu : IsUnitary (auxHom α β (W.shuffle B A)) :=
    (W.shuffle_unit (separated_iff.mp hs).2.2).map (auxStar _ _)
  rw [W.resort_turn,←turnBy_move hu.right hh,turnBy_remove hu.left]

lemma resort_probe (hs : Separated (B++A)) :
    Dressing.lift (W.resort hs) (W.probeList (A++B)) = W.probeList (B++A) :=
  funext fun z => W.resort_apply hs (W.shuffle_probe hs z)

lemma resort_edge (hs : Separated (B++A)) (hw : width c ≤ m) :
    extendStar _ (W.resort hs) (W.edge (A++B) m c) = W.edge (B++A) m c := by
  rw [edge,←start_map _ _ (W.probeList_smooth _) hw,W.resort_probe]
  rfl

lemma resort_gate (hs : Separated (B++A)) (m : ℕ) :
    extendStar _ (W.resort hs) (W.blockGate (A++B) m).R = (W.blockGate (B++A) m).R := by
  simp only [blockGate,encode_extend,W.resort_apply hs (W.shuffle_rows hs m)]

end Network
end Laurent
end Kpz.ThermalCurrent
