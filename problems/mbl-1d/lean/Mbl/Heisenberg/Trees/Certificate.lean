module

public import Mbl.Heisenberg.Trees.Size
public import Mbl.Heisenberg.Rotation.Family

/-!
# The two counting estimates for scalar terms

The same constant controls the number of full trees at fixed weight and
the lists of energy comparisons at fixed coding length. If all singleton
and list tests succeed, their deterministic consequence bounds the total
loss of a tree by its weight.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

structure Certificate (b : Grid) (q : ℕ) extends Family b q where
  trees : Span → ℕ → Finset (Tree b)
  mem : ∀ I w T, T ∈ trees I w ↔ T.Valid ∧ T.span = I ∧ T.weight = w
  count_trees : ∀ I w, ((trees I w).card : ℝ) ≤ Real.exp ((q : ℝ)*b.B*w)
  bound : ∀ I, I.Valid b → ∀ (H : ℝ) (loss : Key b → ℝ), 0 ≤ H →
    (∀ g, 0 ≤ loss g) →
    (∀ g, g.Valid → g.span.Within I → loss g ≤ H*g.r) →
    (∀ J, J.Valid b → J.Within I → ∀ l, 1 ≤ l → ∀ u ∈ tests J l,
      (u.map loss).sum ≤ H*l) →
    ∀ T : Tree b, T.Valid → T.span = I → ∀ s, T.cost loss s ≤ (q : ℝ)*H*T.weight

end Mbl.Heisenberg.Rotation
