import Kpz.ThermalPressure.TimeMoment
import Kpz.ThermalPressure.RationalTransport

/-!
# Testing the physical transport laws by the signed time factor
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.Yangian.BoundaryRow Kpz.Experiment Finset
variable {N m L : ℕ} [NeZero m] [NeZero L] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) {c : Flows} {t : ℝ}

open Kpz.Yangian.RationalSquare

open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
variable {k : ℕ} (site : RowIndex k) {b : ℂ}
    (hv : V.act v ≠ 0) (hb : b * N = k)
    (ha : G.Cadj = 2 * k) (hρ : (ratio k (site.1.val+1) (site.2+1)).re = k * V.cT)

include hv

include hb ha hρ

/-- In any admissible cell size, the coefficient measuring the speed of
a rectangular row can be read from an ordinary Gibbs expectation. -/
theorem time_window (x : Coeff m) (β : ℝ) (hc : Periodic.width x.val + 1 ≤ L) :
    Tendsto (Q.windowOverlap hc v β) atTop
      (𝓝 ((2 * ((∑ i, (v i)^2) / k) * timeFactor site Q b x β : ℝ) : ℂ)) := by
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by have := site.1.isLt;omega)
  have hw := (length_positive v hv).ne'
  rw [time_overlap Q v site hv hb ha hρ x β,mul_div_cancel₀ _ (by positivity)]
  exact Q.microscopic_overlap hc v β

/-- This equivalence includes the infinite-temperature value, where the
quotient defining the speed away from zero is continued by a derivative. -/
theorem time_zeros (x : Coeff m) (β : ℝ) :
    β ∈ Q.thermalZeros x.val ↔ timeFactor site Q b x β = 0 := by
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by have := site.1.isLt;omega)
  have hw := (length_positive v hv).ne'
  rw [Q.mem_thermalZeros v β hv,time_overlap Q v site hv hb ha hρ x β,
    div_eq_zero_iff,or_iff_left (by positivity)]

theorem time_transport (x : Coeff m) (β : ℝ) (h : timeFactor site Q b x β ≠ 0) :
    Laws (Q.physicalCharge (fits x) v β hv).spectrum.symm
      (Q.physicalCharge (fits x) v β hv).correlation ∧
    RecurrentSpreading (Q.physicalCharge (fits x) v β hv).correlation :=
  Q.hierarchy_spreading (fits x) v β hv (mt (time_zeros Q v site hv hb ha hρ x β).mp h)

end Kpz.ThermalPressure
