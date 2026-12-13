module

public import Squeezing.QuarticThermalDefect
public import Squeezing.PolarizedCasimir

@[expose] public section

/-! The polarized vector has zero curvature in the defect model. -/

noncomputable section
namespace Squeezing.QuarticThermal

open ChainOperators HybridCasimir HybridQuench GuardHilbert
variable {N : ℕ} {Edge : Type*} [Fintype Edge]

theorem defect_plusX (l r : Edge → Fin N) (J : Edge → ℝ) :
    defect l r J (plusX N) = 0 := by
  rw [defect,sub_apply,smul_apply,sub_apply,smul_apply,one_apply_eq_self,
    casimir_plusX,sub_self,smul_zero,smul_apply,
    exchange_kills_symmetric l r J _ (plusX_symmetric _),smul_zero,sub_zero]

theorem soft_energy (l r : Edge → Fin N) (J : Edge → ℝ) :
    expval (soft l r J) (plusX N) = expval (magnet l r J 0) (plusX N) := by
  unfold expval soft curved magnet
  rw [add_apply,mul_apply_eq_comp,defect_plusX,map_zero,add_zero]

end Squeezing.QuarticThermal
