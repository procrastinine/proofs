import Kpz.YangianEnergy.Flows
import Kpz.YangianEnergy.Observation

/-!
# Zero-field Gibbs observables for the whole hierarchy

Use the true current of the interaction specified by the coefficient
vector c, and insert the centered charge of its shifted vector.
Conservation, all zero means and the drift derivative hold on every
ring on which the successor fits.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast
open scoped Matrix.Norms.Operator ContDiff

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy

namespace RationalSquare

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)

/-- A common representation of the energy, successor and spin by
fixed bonds after grouping m sites into each cell. -/
def Grouped (m : ℕ) [NeZero m] (c : Flows) (q : One d) : Prop :=
  ∃ η W Y : Two (d^m), ηᴴ = η ∧ Wᴴ = W ∧ Yᴴ = Y ∧
    ∀ (L : ℕ) [NeZero L] (hL : 4 ≤ L), ∃ e : Cfg d (m*L) ≃ Cfg (d^m) L,
      Matrix.reindex e e (Q.flow (m*L) c) = hamiltonian hL η ∧
      Matrix.reindex e e (Q.flow (m*L) (shift c)) = hamiltonian hL W ∧
      Matrix.reindex e e (charge q) = hamiltonian hL Y

variable [NeZero d] [NeZero L]

def flowCurrent (L : ℕ) [NeZero L] (c : Flows) (q : One d) : ChainOp d L :=
  totalCurrent (fun i => Q.flowDensity i c) q

theorem flow_continuity (c : Flows) (v : Fin N → ℝ) (j : Fin L) :
    Complex.I • adM (Q.flow L c) (loc j (V.act v)) =
      cutCurrent (fun i => Q.flowDensity i c) (V.act v) (j-1) -
      cutCurrent (fun i => Q.flowDensity i c) (V.act v) j := by
  rw [Q.flow_density_sum]
  exact cut_continuity (fun i => Q.flowDensity_direction c i v) j

def flowRing {c : Flows} (hc : width c + 1 ≤ L) (β : ℝ) (v : Fin N → ℝ) :
    ThermalHierarchy.Ring :=
  ThermalHierarchy.Ring.observe β (Q.flow_herm c) (charge_star (V.act_herm v))
    (Q.flow_herm (shift c)) (totalCurrent_star (Q.flowDensity_herm c) (V.act_herm v))
    (Q.flow_direction c v) (Q.flow_commute (by omega) ((width_shift c).trans hc))
    (Q.flow_direction (shift c) v).symm

theorem flow_means {c : Flows} (hc : width c + 1 ≤ L) (β : ℝ) (v : Fin N → ℝ) :
    let P := Q.flowRing hc β v
    gibbs P.H β P.Q = 0 ∧ gibbs P.H β P.X = 0 ∧ gibbs P.H β P.J = 0 :=
  ⟨gibbs_charge (Q.flow_spin c) v β, ThermalHierarchy.Ring.observe_centered ..,
    gibbs_totalCurrent (Q.flow_spin c) (Q.flowDensity_spin c) v β⟩

theorem flow_derivative {c : Flows} (hc : width c + 1 ≤ L) (β : ℝ) (v : Fin N → ℝ) :
    let P := Q.flowRing hc β v
    (-deriv (P.drift β L) 0) =
      (gibbs (Q.flow L c) β (charge (V.act v) * ThermalState.centered (Q.flow L c) β (Q.flow L (shift c)) *
        Q.flowCurrent L c (V.act v))).re / L :=
  (Q.flowRing hc β v).derivative_of_zero (Q.flow_means hc β v).2.1 L

end RationalSquare

end Kpz.Yangian
