import Kpz.YangianEnergy.TraceEdges
import Kpz.YangianEnergy.Susceptibility

/-!
# From the two physical Ward identities to the static criterion

The finite-ring calculations fix all the weights in the lower bound
for the Hessian. Their sum is independent of the decomposition.
Only the exchange derivative and the boundary pressure response are
needed to invoke the exceptional-temperature criterion.
-/


noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy


namespace RationalSquare

variable {N d : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ)

theorem total_pairWeight :
    ∑ e, Q.pairWeight v e = 2 * Q.susceptibility v 0 / G.Cadj := by
  rw [Fintype.sum_prod_type, Q.susceptibility_zero, ← SpinTrace.mass Q.S.pair v,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => (Finset.sum_div ..).symm

variable {C : ℝ} (hv : V.act v ≠ 0) (hC : 0 < C)
    (hex : ∀ x, direction (Q.moment v) x (axis 0) = -2/C * Q.susceptibility v x)

include hv hC hex in
theorem trace_curvature {c : Flows} {n : ℕ} (hn : ∀ i ∈ c.support, i ≤ n) (hc : c n ≠ 0) :
    ∑ e, (4/C * Q.pairWeight v e) * (c n * n.factorial * (Q.pairFrequency e)^n)^2 ≤
      deriv (deriv fun t : ℝ => Q.moment v (t • c)) 0 :=
  (Q.momentTrace v).trace_bound (Q.momentEdges v hv hC hex) hn hc

def hierarchyStatic (hv : V.act v ≠ 0) (hC : 0 < C)
    (hex : ∀ x, direction (Q.moment v) x (axis 0) = -2/C * Q.susceptibility v x)
    (B : Boundary (Q.moment v) C (Q.susceptibility v 0)) :
    Static (Q.moment v) (Q.susceptibility v) C where
  trace := Q.momentTrace v
  edges := Q.momentEdges v hv hC hex
  boundary := B
  zero := Q.moment_zero v
  casimir := hC
  positive := Q.susceptibility_pos v hv
  exchange := hex

end RationalSquare
end Kpz.Yangian
