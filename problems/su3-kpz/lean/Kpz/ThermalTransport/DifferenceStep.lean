import Kpz.Asymp

/-!
# Recurrence for mixed differences

The diagonal term may contract. A non-diagonal term creates a set A
of sites or uses the commutator term on a set L of older sites which
are traced. Creation at a traced site has a second small factor.
-/

noncomputable section
open Finset

namespace Kpz.ThermalTransport

variable {ι : Type*} [DecidableEq ι]

/-- One step of the mixed difference estimate. -/
def diffStep (θ μ : ℝ) (f : Finset ι → Finset ι → ℕ → ℝ) (S U : Finset ι) (k : ℕ) :=
  θ * f S U k + ∑ A ∈ S.powerset, ∑ L ∈ (U \ A).powerset,
    if A = ∅ ∧ L = ∅ then 0 else
      μ^(A.card + L.card + (A ∩ U).card) * f (S \ A) (U \ (A ∪ L)) k

end Kpz.ThermalTransport
