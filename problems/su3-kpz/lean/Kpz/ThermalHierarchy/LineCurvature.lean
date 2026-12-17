module

public import Kpz.ThermalHierarchy.Potential

/-!
# A criterion for the overlap calculus

A strictly positive second derivative on each nonconstant line suffices.
This formulation also applies when the coefficient space has no topology.
-/

@[expose] public section
noncomputable section
open Set

namespace Kpz.ThermalHierarchy

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {M : E → ℝ}

theorem CutPotential.of_curvature (hz : M 0 = 0)
    (ha : ∀ x d : E, AnalyticOnNhd ℝ (fun t : ℝ => M (x + t • d)) univ)
    (hc : ∀ d : E, d ≠ 0 → ∀ (x : E) (t : ℝ),
      0 < deriv (deriv fun t : ℝ => M (x + t • d)) t) :
    CutPotential M where
  zero := hz
  analytic := ha
  curvature d hd := by simpa using hc d hd 0 0
  convex := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b h₁ h₂ hab
    by_cases he : y = x
    · subst y
      rw [← add_smul,← add_smul,hab,one_smul,one_smul]
    have hline := strictConvexOn_of_deriv2_pos' convex_univ
      (ha x (y-x)).continuousOn (fun t _ => hc (y-x) (sub_ne_zero.mpr he) x t)
    have eq : x + b • (y-x) = a • x + b • y := by
      rw [show a = 1 - b by linarith]
      module
    simpa only [smul_eq_mul,mul_zero,mul_one,zero_add,zero_smul,add_zero,one_smul,add_sub_cancel,eq]
      using hline.convexOn.2 (mem_univ (0:ℝ)) (mem_univ 1) h₁ h₂ hab

end Kpz.ThermalHierarchy
