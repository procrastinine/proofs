module

public import Squeezing.GraphSpinAngleReadout

@[expose] public section

/-!
# A size-uniform comparison from the Hamiltonian to the two measured spins
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
variable {S q a b : ℝ} {d i j k l N : ℕ}

open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture GraphEnergy
  GraphDynamics Mixed Velocity GraphCost
open scoped InnerProductSpace
open GibbsSymmetry
variable {p : Parameters} {K T : Op N} {x z : Mat N} {r c : ℝ}
variable {m f : ℕ} {α γ : ℝ} {y : Space N}
local notation "g" => generator K p.J x z
local notation "r₀" => GraphEnergy.cost x x z
local notation "F" => restrict g m
local notation "E" => error x z

open Filter
open scoped Topology

theorem uniform (p : Parameters) (a : ℝ) : Uniform p a := by
  obtain ⟨ε,hε,he⟩ := cutoff p
  refine ⟨ε,coefficient p a,hε,coefficient_pos p a,?_⟩
  filter_upwards [he] with N hn K x z h hr
  obtain ⟨m,f,α,γ,r,hm,hb,ht⟩ := hn.2 K x z h hr
  exact finite h hn.1 hm hb ht a

end Squeezing.GraphSpin.Angle
