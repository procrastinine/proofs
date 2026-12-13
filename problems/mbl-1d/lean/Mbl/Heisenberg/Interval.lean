module

public import Mbl.Heisenberg.Charge
public import Mbl.Heisenberg.Locality.Support

/-!
# Local corrections to a cumulative number operator

The left endpoint of the interval is x + 1. Corrections to the count at
x may act anywhere in the interval. The current then acts only in the
interval and on its two neighbours.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.Memory.Ising Mbl.LateTime
open scoped Matrix.Norms.L2Operator

/-- A local test for an insulating interval. The small quantity is a
commutator with the actual Hamiltonian including both boundary bonds. -/
def Insulating (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (l : ℕ) (ε : ℝ) : Prop :=
  ∃ D : Op Λ, IsSelfAdjoint D ∧ Supported (Finset.Ioc x (x + l)) D ∧ ‖D‖ ≤ l ∧
    ‖H Λ W ω * (left Λ x + D) - (left Λ x + D) * H Λ W ω‖ ≤ ε

/-- Two insulating intervals around the origin at successive length scales.
Their locations may depend on the sample, but are fixed before the
thermodynamic limit. -/
def ThermalPair (W : ℝ) (ω : ℤ → ℝ) (b g C : ℝ) (l₀ : ℕ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ l : ℕ, l₀ ≤ l → ∃ x y : ℤ,
    x + l < -(l : ℤ) ∧ (l : ℤ) ≤ y ∧
    (-(x : ℝ)) ≤ K * (l : ℝ)^2 * Real.exp (b*l) ∧
    (y : ℝ) + l ≤ K * (l : ℝ)^2 * Real.exp (b*l) ∧
    ∀ᶠ n : ℕ in Filter.atTop,
      Insulating (box n) W ω x l (C * Real.exp (-g*l)) ∧
      Insulating (box n) W ω y l (C * Real.exp (-g*l))

end Mbl.Heisenberg
