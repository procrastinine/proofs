module

public import Mbl.Heisenberg.Charge

/-!
# Position weights for the signed second spatial moment
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.Memory.Ising Mbl.LateTime
open scoped Matrix.Norms.L2Operator

/-- Open-chain second moment, averaged over the initial site. -/
def finiteMoment (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (t : ℝ) : ℝ :=
  (∑ i ∈ Λ, ∑ j ∈ Λ, ((i : ℝ) - j)^2 * finiteCorr Λ W ω i j t) / (Λ.card : ℝ)

/-- The polarization in units of the up-spin count, measured from
one site beyond the right boundary. -/
def cumulative (Λ : Finset ℤ) : Op Λ := ∑ x ∈ Λ, left Λ x

end Mbl.Heisenberg
