module

public import Kpz.Headline.Wave
public import Kpz.Profile.WaveMomentumTent

/-!
# Two spatial observations of the spin correlation

The height at zero is a rescaled first moment. Moving the observation
changes the height by the triangular average of the correlation.
-/

@[expose] public section

noncomputable section

namespace Kpz.Headline

open Kpz.Profile.UniformColour.Certificate

def firstHeight (c : ℝ → ℤ → ℝ) (N : ℝ) : ℝ :=
  ∑' y : ℤ, |(y:ℝ)/N^2| * c (N^3) y

def height (c : ℝ → ℤ → ℝ) (N x : ℝ) : ℝ :=
  firstHeight c N + Clock.cosineIncrement (rescaled c N) x

@[simp] lemma height_zero (c : ℝ → ℤ → ℝ) (N : ℝ) :
    height c N 0 = firstHeight c N := by
  simp [height, Clock.cosineIncrement, Kpz.Profile.UniformColour.phase]

end Kpz.Headline
