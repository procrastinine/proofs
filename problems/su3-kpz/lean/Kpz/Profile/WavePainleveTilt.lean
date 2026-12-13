module

public import Kpz.Profile.WavePainleveStationary

/-!
# Dependence of the normalized pair on the spatial coordinate
-/

@[expose] public section

noncomputable section

open Set Filter Real
open scoped Topology

namespace Kpz.Profile.Painleve

variable {q v H F G U V I : ℝ → ℝ} {y a b : ℝ}

/-- For a nonnegative spatial coordinate y, the two coordinates are
functions of the edge variable s. Their derivatives in y are determined
by the same scalar solution as the derivatives in s. -/
structure Tilt where
  q : ℝ → ℝ
  v : ℝ → ℝ
  X : ℝ → ℝ → ℝ
  Y : ℝ → ℝ → ℝ
  scalar : HastingsMcLeod q v
  pair : ∀ {y}, 0 ≤ y → Lax q y (X y) (Y y)
  continuous_X : ∀ s, ContinuousOn (fun y => X y s) (Ici 0)
  continuous_Y : ∀ s, ContinuousOn (fun y => Y y s) (Ici 0)
  first : ∀ {y}, 0 < y → ∀ s, HasDerivAt (fun z => X z s)
    (((s-y^2+2*q s^2)*X y s - 2*(y*q s+v s)*Y y s)/2) y
  second : ∀ {y}, 0 < y → ∀ s, HasDerivAt (fun z => Y z s)
    ((2*(v s-y*q s)*X y s - (s-y^2+2*q s^2)*Y y s)/2) y
  primitive : ∀ {y}, 0 ≤ y → Cumulative (X y) (Y y) y (fun s =>
    (s-y^2+2*q s^2)*X y s*Y y s - v s*(X y s^2 + Y y s^2) +
      y*q s*(X y s^2 - Y y s^2))

end Kpz.Profile.Painleve
