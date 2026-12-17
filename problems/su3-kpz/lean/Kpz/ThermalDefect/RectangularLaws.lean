import Kpz.ThermalDefect.RectangularChart

/-!
# Width and strict curvature for every rectangular site

A rectangular physical representation and a defining SU basis suffice.
No spectra, intertwiners, auxiliary modules, end asymptotics or
nonvanishing assumptions on matrix elements are inputs.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.Profile Kpz.Profile.Scatter
open Kpz.Profile.Scatter.Sectors Kpz.ThermalState.Fusion
open Kpz.ThermalPressure Kpz.Profile.Cut Kpz.CurrentBound

namespace Kpz.ThermalDefect.Slots.Rectangular

variable {n d p a s b m : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (B : RectangleModule (Fin p) d b m) (hS : IsDefiningSU S) (hb : b ≤ d)
open Kpz.ThermalPressure Kpz.ThermalHierarchy Kpz.Profile.Scatter.Cell
open Kpz.Profile.Scatter.RectangleModule

variable {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
  (F : PhysicalFamily (square D hS (rank_bound site)) site)

open Kpz.ThermalDefect Kpz.ThermalState Kpz.Profile.Cut.Jet

variable {r : ℕ} [NeZero r]

theorem all_widths :
    ∃ F : PhysicalFamily (square D hS (rank_bound site)) site,
      Canonical hS D F ∧ ∀ {r : ℕ} [NeZero r]
        (L : Line (square D hS (rank_bound site)) r) (t : ℝ) (j : Fin 3),
        WidthExpansion (jets (ratios L F.rows) t j) (series (endEnergy L (factor d)) t j) := by
  obtain ⟨F,hc⟩ := physical_family hS D
  refine ⟨F,hc,?_⟩
  intro u _ L t j
  exact rectangular_width (charts hS D F hc) (probe_swap hS D F)
    (probe_trace hS D F) L t j

theorem strict_curvature (L : Line (square D hS (rank_bound site)) r)
    (hn : L.b ≠ 0) (t : ℝ) :
    0 < deriv (deriv (endValue L (factor d))) t ∧
    deriv (deriv (speed site L (factor d))) t < 0 := by
  obtain ⟨F,hc⟩ := physical_family hS D
  exact rectangular_curvature (charts hS D F hc) (probe_swap hS D F)
    (probe_trace hS D F) L hn t

end Kpz.ThermalDefect.Slots.Rectangular
