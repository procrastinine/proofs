import Kpz.Profile.WaveAngleLag

/-!
# Change of a paired cut between two shifts

The natural parameter for the variation near the strip edge is
the shift increment divided by the sum of the two distances to
the edge. A local estimate in this parameter suffices for the
moment estimates of the transported charge.
-/

noncomputable section

open Matrix

namespace Kpz.Profile.Cut

variable {d : ℕ} [NeZero d]

def LocalDifference (Q : Matrix (Fin d) (Fin d) ℂ) (i : RowIndex d) (δ : ℝ) : Prop :=
  ∀ (u x y : ℝ) (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1), y-x ≤ δ →
    ‖cutDifference Q i u x y (by rw [abs_of_nonneg hx]; exact (hxy.trans hy).le)
      (by rw [abs_of_nonneg (hx.trans hxy.le)]; exact hy.le)‖^2 ≤
      4*10^6 * (d:ℝ) * Real.log (2*d) *
        (Real.log (2*((i.2:ℝ)+1)) * (y-x)^2 + Angle.ratio x y ^ 2)

end Kpz.Profile.Cut
