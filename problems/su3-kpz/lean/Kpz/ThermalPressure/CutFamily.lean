import Kpz.ThermalPressure.CutAverage
import Kpz.ThermalPressure.KernelExterior

/-!
# Rows with exterior registers

The physical family with exterior registers and the lists of the tracial
comparison use the same rows: a cut that realizes a row of the family also
realizes the row of the exterior register.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell

namespace Kpz.ThermalPressure.Kernel

/-- A family whose registers can be replaced by the exterior registers in every statement. -/
def IsExterior {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
    (hS : IsDefiningSU S) {site : RowIndex d}
    (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
    (F : PhysicalFamily (square D hS (rank_bound site)) site) : Prop :=
  ∀ (i : RowIndex d) (P : ∀ T : SpectralRow (square D hS (rank_bound site)),
    RectangleModule T.Aux d (i.1.val+1) (i.2+1) → Prop),
    P (exteriorRow hS D (height_lt i).le (i.2+1)) (exteriorRectangle (height_lt i).le (i.2+1)) →
      P (F.row (i.1.val+1) (i.2+1)) (registers F i)

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)} {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {F : PhysicalFamily (square D hS (rank_bound site)) site}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1}
  {v : Fin n → ℝ}

/-- The cuts of the family are cuts for the exterior registers. -/
theorem exterior_rows (hE : IsExterior hS D F)
    (X : FamilyRows hS D F hc g v) :
    ∃ Y : ExteriorRows hS D hc g v, Y.rows.cut = X.cut := by
  have h (i : RowIndex d) := hE i (fun T R => ∀ (u : ℝ)
    (K : g.PhysicalCut (cellSpin ((spin hS D).act v) m)),
    Kpz.ThermalCurrent.Realizes (cellGate (rowGate (rectangleRow
      hS D R) u) m) ((unitScale (R.aux S hS (rank_bound i))).act v) K →
    Kpz.ThermalCurrent.Realizes (cellGate (rowGate (rectangleRow
      hS D (register i)) u) m)
        ((unitScale ((register i).aux S hS (rank_bound i))).act v) K) (fun u K hK => hK)
  exact ⟨⟨⟨X.cut,fun i u => h i u _ (X.realizes i u)⟩⟩,rfl⟩

end Kpz.ThermalPressure.Kernel
