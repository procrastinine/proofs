import Kpz.ThermalPressure.SwapChart
import Kpz.ThermalPressure.PhysicalEnd
import Kpz.ThermalPressure.Time

/-!
# Thermal consequences of a rectangular realization

Both conclusions use a single physical copy and the spectra of individual
pairs. The thermal identities, including the scalar difference of the two
branches and its pole, follow from these data.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open Kpz.Yangian.Thermodynamic
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet

variable {d N k m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V} {site i : RowIndex k}
    {α : Type} [Fintype α] [DecidableEq α] {A : Rep G α}
    {J I L : Type} [Fintype J] [Fintype I] [Fintype L]
    {D : ℕ} {b : ℂ}


namespace Kpz.ThermalPressure

open Kpz.ThermalDefect.Slots

variable {F : PhysicalFamily Q site} {A : ∀ i, Rep G (F.rows i).Aux}


theorem rectangular_width (h : ∀ i, Chart (F.rows i) (A i) i D)
    (g : ∀ i, SwapChart (A i))
    (ht : ∀ i j l, ntr ((A i).T j * (A i).T l) = if j=l then (variance i:ℂ)*b else 0)
    (L : Line Q m) (t : ℝ) (j : Fin 3) :
    WidthExpansion (jets (ratios L F.rows) t j) (series (endEnergy L b) t j) := by
  obtain ⟨_,hm,hl⟩ := PhysicalFamily.charts_fusion h g
  exact chart_width h ht hm hl L t j

theorem rectangular_curvature (h : ∀ i, Chart (F.rows i) (A i) i D)
    (g : ∀ i, SwapChart (A i))
    (ht : ∀ i j l, ntr ((A i).T j * (A i).T l) = if j=l then (variance i:ℂ)*b else 0)
    (L : Line Q m) (hb : L.b ≠ 0) (t : ℝ) :
    0 < deriv (deriv (endValue L b)) t ∧ deriv (deriv (speed site L b)) t < 0 := by
  obtain ⟨_,hm,hl⟩ := PhysicalFamily.charts_fusion h g
  exact (chart_bound h m).concavity ht hm hl L hb t

end Kpz.ThermalPressure
