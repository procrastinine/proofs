import Kpz.ThermalPressure.Joint

/-!
# Analytic continuation of the first two thermal variations beyond the strip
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
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows} {U : ℂ → Term α d} {w : ℂ}
variable {k : ℕ} {i : RowIndex k} {L : Line Q m} {D : ℝ}

variable {site : RowIndex k} {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}
    {rows : RowIndex k → SpectralRow Q} {b : ℂ} {A : ∀ i, Rep G (rows i).Aux}
    {r C t : ℝ}

def curveGauge (L : Line Q m) (t : ℝ) (X : ℂ → Fin m → Term α d) (w z : ℂ) :=
  gauge (affineBond (Q.cellEnergy L.base) (Q.cellEnergy L.direction) t)
    (Q.cellEnergy L.direction) z (transferPair L t (X w)) (registerMap α Q m L.b (X w))

def output (F : ℂ → ℂ) : Fin 3 → ℂ := ![F 0 - 1,slope F,bend F]
def profile (Z : ℝ → Family k) (t : ℝ) : Fin 3 → Family k :=
  ![Z t - 1,Fusion.first Z t,Fusion.second Z t]
def series (J : ℝ → ℂ) (t : ℝ) : Fin 3 → ℂ := ![J t,deriv J t,deriv (deriv J) t]

set_option maxHeartbeats 600000 in
lemma curveGauge_analytic {X : ℂ → Fin m → Term α d}
    (h : Disk (affineBond (Q.cellEnergy L.base) (Q.cellEnergy L.direction) t)
      (Q.cellEnergy L.direction) r C)
    (hx : AnalyticAt ℂ X w) (hb : ‖transferPair L t (X w)‖ + ‖registerMap α Q m L.b (X w)‖ < 1)
    (hn : curveGauge L t X w 0 ≠ 0) (j : Fin 3) :
    AnalyticAt ℂ (fun z => output (curveGauge L t X z) j) w := by
  have ha (c : Flows) : AnalyticAt ℂ (fun u => registerMap α Q m c (X u)) w :=
    ((registerMap α Q m c).toContinuousLinearMap.analyticAt _).comp hx
  have hv : AnalyticAt ℂ (fun u => transferPair L t (X u)) w :=
    (ha L.a).fun_add ((analyticAt_const (v := (t:ℂ))).fun_smul (ha L.b))
  have he := analytic_insertion (F:=curveGauge L t X) (h.insertion (X := fun z => transferPair L t (X z)) (Y := fun z => registerMap α Q m L.b (X z)) hv (ha L.b) hb) hn
  fin_cases j
  · exact he.1
  · exact he.2.1
  · exact he.2.2

lemma curveGauge_agrees {M : Family k} (hl : SiteLaw rows M)
    {X : ℂ → Fin m → Term (rows i).Aux d}
    (h : Disk (affineBond (Q.cellEnergy L.base) (Q.cellEnergy L.direction) t)
      (Q.cellEnergy L.direction) r C)
    (hw : Strip.inside w) (hx : X w = fieldJet m (rows i).U w)
    (hb : ‖transferPair L t (X w)‖ + ‖registerMap (rows i).Aux Q m L.b (X w)‖ ≤ 1)
    (j : Fin 3) :
    output (curveGauge L t X w) j = profile (ratios L rows) t j i w := by
  have he : LocalLine (fun x => ratios L rows x i w) t (curveGauge L t X w) := by
    unfold curveGauge
    rw [hx,←base_eq _ _ _ hw,←dir_eq _ _ hw]
    rw [hx,←base_eq _ _ _ hw,←dir_eq _ _ hw] at hb
    exact gauge_line ((rows i).curve L) w h hb
  fin_cases j
  · exact congrArg (· - 1) he.value
  · exact he.first_log
  · exact he.second_log ((hl.regular L).nonzero t i w hw)

end Kpz.ThermalPressure
