import Kpz.ThermalPressure.WeightChart
import Kpz.ThermalPressure.Temperature

/-!
# The time weight, including its tracial value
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


/-- Apply −∂/∂u and divide by 2π to obtain the time weight.
At zero temperature parameter the divided difference is a derivative. -/
def dividedTilt (Z : ℝ → Family k) (M : Family k) (c : Flows) (β : ℝ) : Family k :=
  if β = 0 then tiltJet Z M 0 c 0 1 else (β:ℂ)⁻¹ • tiltJet Z M 0 c β 0

lemma speed_at_zero (ha : L.a = 0) (site : RowIndex k) (b : ℂ) :
    deriv (speed site L b) 0 = (ratio k (site.1.val+1) (site.2+1)).re * L.b 0 := by
  rw [speed_first,←(real_first L b 0).deriv,end_derivative ha]
  simp

variable {u : ℕ} (h : ∀ i, Chart (rows i) (A i) i u)
    (ht : ∀ i j l, ntr ((A i).T j * (A i).T l) = if j=l then (variance i:ℂ)*b else 0)
    (hm : SourceModel site atoms edge) (hl : SiteLaw rows (siteSource site atoms edge))

include h ht hm hl

theorem chart_time (x : Coeff m) (β : ℝ) :
    let Z := ratios (affine Q 0 x) rows
    let M := siteSource site atoms edge
    WeightLaw (mixedWeight (tiltJet Z M 0 x.val β 0))
      (dividedTilt Z M x.val β) 1 (timeFactor site Q b x β : ℂ) := by
  let L := affine Q 0 x
  have ha : L.a = 0 := rfl
  have hg := chart_weights h ht hm hl L β
  dsimp only
  by_cases hβ : β = 0
  · subst β
    have hv := hg.2
    rw [probability_origin ha,speed_at_zero ha] at hv
    rw [dividedTilt,ite_eq_left rfl,timeFactor_zero]
    rw [show mixedWeight (tiltJet (ratios (affine Q 0 x) rows) (siteSource site atoms edge)
          0 x.val 0 0) = priorWeight from probability_origin ha _ _]
    exact hv.prior _
  have hx : timeFactor site Q b x β = speed site L b β / β := by
    rw [timeFactor_nonzero Q site b x hβ]
    have he := congrFun (potential_ray site Q b x) β
    rw [potential,Pi.neg_apply,neg_inj] at he
    exact congrArg (· / β) he
  rw [dividedTilt,ite_eq_right hβ,hx,Complex.ofReal_div,div_eq_inv_mul]
  exact hg.1.smul _


end Kpz.ThermalPressure
