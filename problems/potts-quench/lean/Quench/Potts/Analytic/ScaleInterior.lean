module

public import Quench.Potts.Analytic.StripMap

/-!
# Strict contraction of the strip coordinate away from the edges
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Inversion

open Real

variable {t : ℂ}

theorem scale_inside (h : |t.re| < 1/2) : ‖scale t‖ < 1 := by
  let z : ℂ := ((π/2 : ℝ) : ℂ) * t
  have hx := abs_lt.mp h
  have hr : z.re = π/2*t.re := by simp [z]
  have hc : 0 < cos (2*z.re) := by
    rw [hr]
    exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos],by nlinarith [pi_pos]⟩
  rw [cos_two_mul'] at hc
  rw [scale, Complex.tan, norm_div, div_lt_one (norm_pos_iff.mpr (scale_denom h.le))]
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [sin_norm,cos_norm]
  change sin z.re ^ 2 + sinh z.im ^ 2 < cos z.re ^ 2 + sinh z.im ^ 2
  linarith

end Quench.Potts.Inversion
end
