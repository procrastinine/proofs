module

public import Mbl.Heisenberg.Model

/-!
# Observables on the line

Each limit ranges over finite sets of integer sites directed by inclusion.
Convergence is proved in the correlation and domain wall estimates, so
one may also take the limit along any increasing exhaustion.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator

open Filter

/-- The infinite-temperature two-spin correlation before disorder averaging. -/
def lineCorr (W : ℝ) (ω : ℤ → ℝ) (i j : ℤ) (t : ℝ) : ℝ :=
  limUnder atTop fun Λ => finiteCorr Λ W ω i j t

/-- Probability of at least `a` overturned spins to the left of a domain wall. -/
def lineWallTail (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (t a : ℝ) : ℝ :=
  limUnder atTop fun Λ => wallTail Λ W ω x t a

end Mbl.Heisenberg
