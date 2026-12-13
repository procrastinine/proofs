module

public import Mbl.Heisenberg.Rotation.Keys

/-!
# Families of ordered comparisons

Each list is assigned a positive integer coding length. This length
bounds the size of its root and the number of entries in the list.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset

/-- Uniform bounds for the lists over each root interval. -/
structure Family (b : Grid) (q : ℕ) where
  tests : Span → ℕ → Finset (List (Key b))
  count : ∀ I, I.Valid b → ∀ l, 1 ≤ l →
    ((tests I l).card : ℝ) ≤ Real.exp ((q : ℝ)*b.B*l)
  valid : ∀ I, I.Valid b → ∀ l, 1 ≤ l → ∀ u ∈ tests I l,
    I.len ≤ q*l ∧ u.length ≤ q*l ∧ Key.Ordered u ∧
      (∀ g ∈ u, g.Valid) ∧ (∀ g ∈ u, g.span.Within I)

end Mbl.Heisenberg.Rotation
