module

public import Mbl.Heisenberg.Trees.Budget

/-!
# Uniform tree and comparison estimates

The same finite sets work at every value of the fields. Neither the
number of cells nor the numerical values of matrix entries appear in
the constant. All denominators are charged with their possible triple
multiplicity.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

def treeCertificate (b : Grid) : Certificate b 2200000 where
  toFamily := Tree.family b 2200000 (by decide)
  trees := Tree.full b
  mem _ _ _ := Tree.mem_full
  count_trees I w := by
    push_cast
    exact (Tree.card_full b I w).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
  bound I _ H loss hn _ ht hl T hT he s := by
    subst I
    push_cast
    exact hT.cost_le hn ht hl s

theorem exists_certificate : ∃ q : ℕ, 3 ≤ q ∧ ∀ b : Grid, Nonempty (Certificate b q) :=
  ⟨2200000,by decide,fun b => ⟨treeCertificate b⟩⟩

end Mbl.Heisenberg.Rotation
