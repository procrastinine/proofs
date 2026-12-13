module

public import Kpz.Profile.WavePainleveIntegral

/-!
# The weight in the spatial curvature of a normalized height
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.Painleve

/-- The cumulative tail S has derivative F−1 and vanishes at positive
infinity. Keeping S explicit lets us prove positivity and the integration
by parts formula separately. -/
def curvatureWeight (β : ℝ) (q v H F S : ℝ → ℝ) (s : ℝ) : ℝ :=
  F s * ((4-β) * q s^2 + H s^2 + 4 * (v s / q s) * H s) -
    4*s*(1-F s) + 2*S s

end Kpz.Profile.Painleve
