import Kpz.ThermalCurrent.VertexLaurentLayout
import Kpz.ThermalCurrent.VertexShiftPair
import Kpz.ThermalCells.CellSweep
import Kpz.ThermalCurrent.VertexLaurentDescending

/-!
# Two adjacent cells recover the full microscopic sweep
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


open Kpz.ThermalState

def packPair (α : Type) [Fintype α] [DecidableEq α] (d m : ℕ) :
    Joint α d (m*2) →⋆ₐ[ℂ] Joint α (d^m) 2 :=
  { Cells.extend α (cellMap d m 2).toAlgHom with
    map_star' := fun X => (Cells.extend_star _ (fun _ => (conjTranspose_reindex ..).symm) X) }

lemma packPair_site (X : Obs d (m*2)) :
    packPair α d m (siteHom α _ X) = siteHom α _ (cellMap d m 2 X) :=
  Cells.extend_site _ _

lemma packPair_aux (X : Mat α) :
    packPair α d m (auxHom α _ X) = auxHom α _ X :=
  Cells.extend_aux _ _

lemma packPair_lift (f : Emb α β) (X : Joint α d (m*2)) :
    extendStar _ f (packPair α d m X) = packPair β d m (extendStar _ f X) := by
  rw [kron_decomp X]
  simp only [map_sum,map_smul,map_mul,packPair_aux,packPair_site,extendStar_aux,extendStar_site]

lemma packPair_hs [Nonempty α] (X : Joint α d (m*2)) :
    normalizedHS (packPair α d m X) = normalizedHS X :=
  normalizedHS_hom _ _

def Sweeps (W : Network (T.rows Q)) (A : List (Slot (T.rows Q) α)) (R : Gate α (d^m)) :=
  R.Ug (r:=2) = packPair α d m (W.rows (m*2) A)

lemma Sweeps.single (W : Network (T.rows Q)) (s : ℕ) :
    W.Sweeps [bare (T.rows Q) s] (cellGate (((T.rows Q).register s).gate (W.u*s)) m) := by
  rw [Sweeps,ug_cellGate]
  simp only [rows,List.map_singleton,List.prod_singleton]
  rfl

lemma Sweeps.pow (W : Network (T.rows Q)) (s n : ℕ) :
    W.Sweeps (columns (T.rows Q) s n) ((cellGate (((T.rows Q).register s).gate (W.u*s)) m).pow n) := by
  induction n with
  | zero =>
    change (Gate.unitGate (d^m)).Ug (r:=2) = packPair Unit d m (W.rows _ [])
    rw [Gate.unitGate_Ug,rows,List.map_nil,List.prod_nil,map_one]
  | succ n ih =>
    let U := cellGate (((T.rows Q).register s).gate (W.u*s)) m
    have he : U.Ug (r:=2) = packPair _ d m (W.rows (m*2) [bare (T.rows Q) s]) :=
      Sweeps.single W s
    change (U.stack (U.pow n)).Ug (r:=2) = packPair ((T.rows Q).Carrier s × Regs ((T.rows Q).Carrier s) n) d m
      (W.rows _ ((columns (T.rows Q) s n).map (Slot.map (siteStar ((T.rows Q).Carrier s) _)) ++
        [bare (T.rows Q) s].map (Slot.map (auxStar _ _))))
    change (U.pow n).Ug (r:=2) = _ at ih
    rw [Gate.stack_Ug,ih,he,←ThermalTransport.Auxiliary.extend_first,←ThermalTransport.Auxiliary.extend_second,packPair_lift,
      packPair_lift,rows_append,←rows_map,←rows_map,map_mul]

def rawCut (R : Gate α (d^m)) (X : Joint α d (m*2)) : CutSeries α (d^m) :=
  cutPair R (packPair α d m X)

lemma rawCut_local (R : Gate α (d^m)) (X : Joint α d (m*2)) : LocalCut (rawCut R X) :=
  cutPair_local _ _

lemma rawCut_middle (R : Gate α (d^m)) (X : Joint α d (m*2)) (n : ℕ) :
    Middle n 1 (rawCut R X n) := cutPair_middle _ _ _

lemma rawCut_hs [Nonempty α] (R : Gate α (d^m)) (X : Joint α d (m*2)) (n : ℕ) :
    normalizedHS (rawCut R X n) = normalizedHS X :=
  (cutPair_hs _ _ _).trans (packPair_hs X)

lemma rawCut_lift (f : Emb α β) (R : Gate α (d^m)) (X : Joint α d (m*2)) (n : ℕ) :
    extendStar _ f (rawCut R X n) = rawCut (liftGate f R) (extendStar _ f X) n := by
  rw [rawCut,cutPair_lift,packPair_lift,rawCut]

end Network
end Laurent
end Kpz.ThermalCurrent
