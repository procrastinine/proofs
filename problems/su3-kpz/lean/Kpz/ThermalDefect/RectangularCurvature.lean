import Kpz.ThermalDefect.RectangularUnit
import Kpz.ThermalPressure.WeakExchange

/-!
# The curvature in the energy-current direction at the trace

At the origin the second directional derivative of the end
free energy is the variance of one local spin current divided
by the defining variance. This holds for every nonzero
traceless Hermitian defining colour.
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

abbrev chain := square D hS (rank_bound site)

def unitCurrent (q : One d) :=
  currentVariance (chain hS D).h8 (D.action q) / (ntr (q * q)).re

def energyLine (hr : 4 ≤ r) := affine (chain hS D) 0 (basisCharge r 1 hr)

lemma origin (v : Fin n → ℝ) (hv : v ≠ 0) (x : Coeff r) :
    deriv (deriv (endValue (affine (chain hS D) 0 x) (factor d))) 0 =
      endVariance (chain hS D) v x 0 / ((∑ i, (v i)^2) / (d:ℝ)) := by
  rw [eq_div_iff (lengths hS v hv).1.ne',end_curvature (by rfl),chain,
    variance_scale hS D v hv,mul_comm]

theorem current_curvature (hr : 4 ≤ r) {q : One d} (hq : q.IsHermitian)
    (ht : Matrix.trace q = 0) (hn : q ≠ 0) :
    0 < unitCurrent hS D q ∧
    deriv (deriv (endValue (energyLine hS D hr) (factor d))) 0 = unitCurrent hS D q ∧
    deriv (deriv (speed site (energyLine hS D hr) (factor d))) 0 =
      -(2/(d:ℝ)) * unitCurrent hS D q := by
  obtain ⟨v,hv,hqv⟩ := spin_exists hS hq ht hn
  let L := energyLine hS D hr
  have hl : L.b ≠ 0 := by
    intro hz
    have he : L.b 1 = 1 := by simp [L,energyLine,affine,basisCharge,ThermalHierarchy.axis]
    rw [hz] at he
    exact zero_ne_one he
  have he : deriv (deriv (endValue L (factor d))) 0 = unitCurrent hS D q := by
    rw [show L = affine (chain hS D) 0 (basisCharge r 1 hr) from rfl,origin hS D v hv,
      two_charge_variance _ _ _ 0 (by simp [basisCharge])]
    unfold unitCurrent
    rw [← hqv,chi hS,← action hS D]
    simp
  refine ⟨he ▸ (strict_curvature hS D L hl 0).1,he,?_⟩
  rw [speed_second,← he,(real_second L (factor d) 0).deriv]

end Kpz.ThermalDefect.Slots.Rectangular
