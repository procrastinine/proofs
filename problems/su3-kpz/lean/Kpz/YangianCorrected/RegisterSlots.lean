import Kpz.YangianCorrected.SlotCompression
import Kpz.YangianCorrected.DoubletBounds
import Kpz.ThermalState.FusionSpin

/-!
# The symmetric spin register in tensor coordinates

The physical interval is an arbitrary matrix algebra. Its partner
consists of doublets in the tensor positions of a two-state chain.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric

open Fundamental
variable {α : Type} [Fintype α] [DecidableEq α]
variable {s : ℕ} {q j : Triple (Mat α)} {M : ℕ → Block (Mat α)}

def register (α : Type) [Fintype α] [DecidableEq α] (s : ℕ) :
    Slots (Mat α) (PairM α (Cfg 2 s)) s where
  physical := auxHom α _
  U i := (siteMU i).map (siteHom α _)
  commute _ _ _ _ := aux_site_comm _ _
  separate i j h a b c d := by
    rw [MU.map_E,MU.map_E,← map_mul,← map_mul,siteMU_E,siteMU_E,loc_comm h]

theorem compatible (α : Type) [Fintype α] [DecidableEq α] (s : ℕ) :
    (register α s).Compatible where
  physical x := (star_auxHom x).symm
  auxiliary i a b := by
    change star (((siteMU (d:=2) i).map (siteHom α _)).E a b) = _
    rw [MU.map_E,star_siteHom,siteMU_star]
    rfl

theorem place (i : Fin s) (X : Block (Mat α)) :
    atSlot (register α s).physical ((register α s).U i) ((register α s).commute i) X =
      thA i (flatten X) := by
  rw [place_entries,Fintype.sum_prod_type]
  rfl

open Kpz.Yangian.Periodic

theorem swap_eq (α : Type) [Fintype α] [DecidableEq α] {i j : Fin s} (h : i ≠ j) :
    (register α s).swap i j = slotPerm α 2 s (Equiv.swap i j) := by
  rw [← pair_permutation α 2 h,← sum_single_kron_single]
  simp only [← mul_kronecker_mul,mul_one,one_mul,map_sum,pair_kron,map_mul]
  rfl

end Kpz.Yangian.Corrected.Symmetric
