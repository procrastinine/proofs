module

public import Squeezing.QuarticThermalSplitModel

@[expose] public section

/-!
# Aligning the polarized energies

Removing $Q^2/N$ from the permutation invariant subspace lowers the
energy of the parallel product by exactly $1/4$. Restoring that constant
on this subspace makes comparisons at the two separately matched Gibbs
temperatures possible.
-/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators ChainProjection HybridCasimir HybridQuench
open scoped InnerProductSpace

variable {N : ℕ} {Edge : Type*} [Fintype Edge]

def shifted (l r : Edge → Fin N) (J : Edge → ℝ) : Op N :=
  split l r J + (((1/4:ℝ):ℂ) • projector N)

theorem shifted_symmetric (l r : Edge → Fin N) (J : Edge → ℝ) :
    (shifted l r J).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪split l r J u + (((1/4:ℝ):ℂ) • projector N) u,v⟫_ℂ =
    ⟪u,split l r J v + (((1/4:ℝ):ℂ) • projector N) v⟫_ℂ
  rw [inner_add_left,inner_add_right]
  exact congrArg₂ (·+·) (split_symmetric l r J u v)
    (((rotational_projector N).scalar (1/4)).symmetric u v)

theorem shifted_conserved (l r : Edge → Fin N) (J : Edge → ℝ) :
    Commute (shifted l r J) (jz N) :=
  (split_conserved l r J).add_left ((rotational_projector N).scalar _).z

end Squeezing.QuarticThermal
