import Kpz.ThermalDefect.RectangularReadout
import Kpz.ThermalPressure.HierarchyPair

/-!
# The two static responses of a rectangular chain

The Gibbs interaction and the flow defining the current can be
arbitrary finite linear combinations of the hierarchy. The same
function determines both responses, independently of the colour.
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
open Kpz.ThermalState Kpz.ThermalPressure Kpz.Yangian.Cells
open Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Yangian.Thermodynamic
variable {r : ℕ} [NeZero r]

open Filter Topology

abbrev K := hierarchySpeed site (chain hS D) (factor d)

theorem regularity :
    ThermalHierarchy.Regular (K hS D) ∧ K hS D 0 = 0 ∧
    (∀ c, ThermalHierarchy.direction (K hS D) 0 c =
      (ratio d (site.1.val+1) (site.2+1)).re * c 0) ∧
    ∀ x, 0 < ThermalHierarchy.direction (K hS D) x (ThermalHierarchy.axis 0) := by
  obtain ⟨v,hv,-⟩ := normal hS
  have hu := (spin hS D).act_ne_zero (spin_positive hS D) v hv
  exact ⟨hierarchySpeed_regular (chain hS D) v site hu (factor d),
    hierarchySpeed_zero (chain hS D) v site hu (factor_rank hS) (adjoint hS) (spin_ratio hS D),
    hierarchySpeed_origin (chain hS D) v site hu (factor_rank hS) (adjoint hS) (spin_ratio hS D),
    hierarchySpeed_positive (chain hS D) v site hu (factor_rank hS) (adjoint hS) (spin_ratio hS D)⟩

theorem static_coefficients {q : One d} (hq : q.IsHermitian)
    (ht : Matrix.trace q = 0) (hn : q ≠ 0) :
    ∃ v : Fin n → ℝ, (spin hS D).act v = D.action q ∧
    (∀ x, (chain hS D).susceptibility v x = (ntr (q * q)).re *
      ThermalHierarchy.direction (K hS D) x (ThermalHierarchy.axis 0)) ∧
    (∀ x c, (chain hS D).drift v c x = (ntr (q * q)).re *
      ThermalHierarchy.direction (K hS D) x (ThermalHierarchy.shift c)) ∧
    (∀ c (β : ℝ), (chain hS D).drift v c (β • c) = 0) ∧
    (∀ x c, (chain hS D).drift v c x / (chain hS D).susceptibility v x =
      ThermalHierarchy.direction (K hS D) x (ThermalHierarchy.shift c) /
        ThermalHierarchy.direction (K hS D) x (ThermalHierarchy.axis 0)) := by
  obtain ⟨v,hv,he⟩ := spin_exists hS hq ht hn
  have hu := (spin hS D).act_ne_zero (spin_positive hS D) v hv
  rw [← he,chi hS]
  exact ⟨v,action hS D v,
    fun x => (hierarchySpeed_susceptibility (chain hS D) v site hu (factor_rank hS)
      (adjoint hS) (spin_ratio hS D) x).symm,
    fun x c => (hierarchySpeed_drift (chain hS D) v site hu (factor_rank hS)
      (adjoint hS) (spin_ratio hS D) x c).symm,
    own_drift (chain hS D) v hu,
    drift_ratio (chain hS D) v site hu (factor_rank hS) (adjoint hS) (spin_ratio hS D)⟩

end Kpz.ThermalDefect.Slots.Rectangular
