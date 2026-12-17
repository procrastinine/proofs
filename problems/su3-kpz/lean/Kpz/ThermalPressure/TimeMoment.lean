import Kpz.ThermalPressure.SpeedMoment
import Kpz.ThermalPressure.Temperature

/-!
# The signed time factor is the normalized static current overlap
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
variable (hc : width c + 1 ≤ m)

open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
variable {k : ℕ} (site : RowIndex k) {b : ℂ}
    (hv : V.act v ≠ 0) (hb : b * N = k)
    (ha : G.Cadj = 2 * k) (hρ : (ratio k (site.1.val+1) (site.2+1)).re = k * V.cT)

include hv

include hb ha hρ

theorem potential_moment (x : Coeff m) :
    potential site Q b x = ((k:ℝ) / ((∑ i, (v i)^2) / k)) * Q.moment v x.val := by
  rw [potential,speed_moment Q v (fits x) site hv hb ha hρ]
  ring

theorem time_overlap (x : Coeff m) (β : ℝ) :
    timeFactor site Q b x β =
      ThermalHierarchy.overlap (Q.moment v) G.Cadj x.val β / (2 * ((∑ i, (v i)^2) / k)) := by
  rw [timeFactor,ThermalHierarchy.overlap,ThermalHierarchy.overlap,ha]
  simp only [potential_moment Q v site hv hb ha hρ,SetLike.val_smul]
  by_cases h : β = 0
  · subst β
    rw [dslope_same,dslope_same,deriv_const_mul_field]
    ring
  · rw [dslope_of_ne _ h,dslope_of_ne _ h,slope_def_field,slope_def_field]
    ring

end Kpz.ThermalPressure
