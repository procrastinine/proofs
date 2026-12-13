module

public import Squeezing.GraphDynamicsComparison
public import Squeezing.GraphSpinSparseError
public import Squeezing.GraphCostAngular

@[expose] public section

/-!
# A uniform angular estimate and its graph dependence
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
variable {S q a b : ℝ} {d i j k l N : ℕ}

open ChainOperators Conjecture Mixed GraphDynamics GraphEnergy

open Velocity GraphCost Filter
open scoped Topology

def error (x z : Mat N) := Sparse.error (z-x) (GraphEnergy.cost x x z)

structure Accuracy (p : Parameters) (a c : ℝ) (K : Op N) (x z : Mat N) : Prop where
  xBound : ∀ t : ℝ, 0 ≤ t →
    ‖(translate (model K p.J a x z) (jx N) t - translate (ideal N a) (jx N) t) (plusX N)‖ ≤
      c*(GraphEnergy.cost x x z + t*error x z)
  yBound : ∀ t : ℝ, 0 ≤ t → Action (model K p.J a x z) a (c*error x z) t (jy N)

def Uniform (p : Parameters) (a : ℝ) :=
  ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧
    ∀ᶠ N : ℕ in atTop, ∀ (K : Op N) (x z : Mat N), Admissible p K x z →
      GraphEnergy.cost x x z ≤ ε*N → Accuracy p a c K x z

end Squeezing.GraphSpin.Angle
