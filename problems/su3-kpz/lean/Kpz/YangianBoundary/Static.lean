import Kpz.YangianBoundary.WardLimit
import Kpz.YangianEnergy.Speed

/-!
# The equilibrium criterion for a rational Yangian hierarchy

All quantities below are determined by the physical rational square
and the selected spin direction. In particular the convexity argument
uses finite Gibbs pressures constructed from the square, and the drift
supremum is taken over actual finite combinations of its charges.
-/

noncomputable section

open Kpz.LaxFamily Kpz.Lax Kpz.ThermalState Kpz.ThermalHierarchy Filter

namespace Kpz.Yangian.RationalSquare

open Periodic BoundaryRow

variable {N d : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) {c : Flows}

def boundary : Boundary (Q.moment v) G.Cadj (Q.susceptibility v 0) where
  ι := Option (Fin N)
  q := none
  p := longitudinal Q v
  split μ := Eventually.of_forall fun u => ⟨longitudinal_splitting Q v μ u⟩
  spin := BoundaryRow.spin V v
  edge := projected Q v
  single := longitudinal_limit Q v
  spin_zero := BoundaryRow.spin_zero V v
  edge_zero := projected_zero Q v
  isotropy j := by rw [Q.susceptibility_zero]; exact spin_deriv V v j
  smooth j x := projected_smooth Q v 0 j x
  sum_rule x := BoundaryRow.sum_rule Q v x

def statics (hv : V.act v ≠ 0) :
    Static (Q.moment v) (Q.susceptibility v) G.Cadj :=
  Q.static_boundary v hv (Q.boundary v)

theorem threshold_test (hv : V.act v ≠ 0) (hc : c ≠ 0) :
    VelocityTest (Q.moment v) (axis 0) (shift c) G.Cadj (Q.susceptibility v) (Q.drift v c) :=
  Q.velocity_test v hv (Q.boundary v) hc

theorem threshold_iff (hv : V.act v ≠ 0) (hc : c ≠ 0) {h : ℝ} (hh : 0 < h) :
    (∃ β : ℝ, 0 < β ∧ overlap (Q.moment v) G.Cadj (h • axis 0 + shift c) β = 0) ↔
      h < threshold (Q.susceptibility v) (Q.drift v c) :=
  (Q.threshold_test v hv hc).exists_iff hh

end Kpz.Yangian.RationalSquare
