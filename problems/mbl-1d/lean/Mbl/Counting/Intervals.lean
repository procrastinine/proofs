module

public import Mbl.Counting.Uniform
public import Mbl.Intervals.Search

/-!
# Charge transfer from the local probability estimates

Combines the dependent field tests in the interval construction with
the two-measurement bound. The spatial estimates on successful trials
are supplied by the cut condition inside UniformBound.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Finset Matrix NormedSpace Mbl.TraceBasis Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

open MeasureTheory Mbl.Intervals Mbl.Probability
open scoped Function

variable {A L D : Type*} {p : Lists.Parameters}
    {ρ g C α : ℝ} {μ : Measure (ℤ → ℝ)} [IsProbabilityMeasure μ]

/-- A tail for all times and all states, conditional only on the
deterministic input for the interval tests and compressed charges,
the preliminary probability estimates, and the one-site field law. -/
theorem transfer (hg : 0 < g) (hC : 0 ≤ C)
    (hα : Real.exp (-p.T)^2 / (g + Real.exp (-p.T)^2) < α)
    (hρ : 0 ≤ ρ) (hμ : ∀ i, ConditionalBound μ i (powerLaw ρ p.β))
    {l₀ : ℕ} (hl₀ : 0 < l₀) {U : ℕ → ℕ → Set ℤ}
    (hd : ∀ k, l₀ ≤ k → Pairwise (Disjoint on U k))
    {fail : ℕ → ℕ → D → Set (ℤ → ℝ)}
    (hs : ∀ k, l₀ ≤ k → ∀ j, Nonempty (Pivots.System A L p ρ μ (U k j) k (fail k j))) :
    UniformBound μ (fun l j => {ω | ∀ d, ω ∉ fail l j d}) l₀ g C α :=
  of_search hg (by positivity : 0 < Real.exp (-p.T)^2) hC hα
    (Pivots.search hρ hμ hl₀ hd hs)

end Mbl.Counting
