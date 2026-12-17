import Kpz.ThermalPressure.RationalHierarchy
import Kpz.ThermalFlow.SiteTransport

/-!
# Finite-temperature transport for each rational square in its physical normalization
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.Yangian
open Kpz.Setting Kpz.ThermalTransport Kpz.ThermalCurrent Kpz.ThermalHierarchy
open Kpz.Rows Kpz.Rows.Finite Kpz.ThermalState
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RationalSquare

open RootConstruction Periodic Cells

variable {N d m n : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {v : Fin N → ℝ} {c : Flows}

open Kpz.Yangian.Range

variable [NeZero m] (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ) (hv : V.act v ≠ 0)
include hv

/-- The density may be placed in any window containing its support, independently
of the cell size used to construct the equilibrium dynamics. The susceptibility,
current, cut and two-point function refer to that same equilibrium state. -/
theorem hierarchy_transport (hw : width c ≤ n+1) (hn : c ≠ 0) :
    SiteTransport (jointDensity Q n c) (V.act v) Q hc v β
      (Q.physicalCharge hc v β hv).spectrum.symm (Q.physicalCharge hc v β hv).correlation := by
  obtain ⟨hu,hr⟩ := Q.hierarchy_estimates
  exact site_transport (joint_trace Q hw) (joint_ends Q hw)
    (Ends.zero.congr (Eventually.of_forall fun _ => (sub_self _).symm))
    hw hn hr hu hc hv β

/-- A single exceptional set for the transport laws and recurrent spreading
works simultaneously for all nonzero spin directions. -/
theorem hierarchy_spreading (hb : β ∉ Q.thermalZeros c) :
    Laws (Q.physicalCharge hc v β hv).spectrum.symm (Q.physicalCharge hc v β hv).correlation ∧
    RecurrentSpreading (Q.physicalCharge hc v β hv).correlation := by
  obtain ⟨hu,hr⟩ := Q.hierarchy_estimates
  exact ⟨hu.laws hc v β hv hr (mt (Q.mem_thermalZeros v β hv).mpr hb),
    Charge.recurrent_spreading _ (hr.recurrent hc v β hv
      (mt (Q.thermalZeros_window v β hv hc).mpr hb))⟩

end Kpz.Yangian.RationalSquare
