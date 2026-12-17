import Kpz.ThermalPressure.PressureKubo
import Kpz.ThermalPressure.ReflectedWalk
import Kpz.ThermalPressure.Affine

/-!
# The second variation of the endpoint partition function as a cut moment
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

theorem spin_response (θ : Bond (d^m)) (Y : One (d^m)) :
    bare (Q.cellEnergy hc) θ 0 (firstMap Q m c ((-Complex.I) • V.act v)) Y =
      (G.Cadj:ℂ)/4 * ((c 0:ℂ) * ntr (V.act v * V.act v) +
        (G.Cadj:ℂ)/2 * (Q.moment v c:ℂ)) := by
  have hh := bare_kubo (Q.cellEnergy hc) θ (firstMap Q m c ((-Complex.I) • V.act v)) Y
  have he := end_covariance_limit Q v hc
  have h := tendsto_nhds_unique he (hh.congr (f₂:=fun n => canonical
      (chainH (Q.cellEnergy hc) n) (Q.leftTerm v c m n) (Q.leftTerm v c m n)) fun n => by
    rw [← leftTerm_response Q v hc n]
    simp only [canonical,LinearMap.coe_mk,AddHom.coe_mk,left_zero Q v hc,zero_mul,sub_zero])
  linear_combination -h/2

end Kpz.ThermalPressure
