import Kpz.Profile.WaveSquareAdvance

/-!
# Maps induced by one factor on a quotient of flags

The source and target quotients are represented by the orthogonal
differences of the two nested subspaces. Removing the drift at
the first column lets us compare the forward and inverse maps in
one moment scale.
-/

noncomputable section

open Matrix MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

open Angular Angular.RankOne

variable {n l r : ℕ}

def drift (n l : ℕ) (t : ℝ) (z : ℂ) : ℝ :=
  ((n:ℝ)-2*l-1)/n * z.im^2*t

def forward (A : Operator n) (U : Group n) (hl : l ≤ n) (hr : r ≤ n) : Operator n :=
  layer (advance A U) hl hr * A * layer U hl hr

def backward (A : Operator n) (U : Group n) (hl : l ≤ n) (hr : r ≤ n) : Operator n :=
  layer U hl hr * A⁻¹ * layer (advance A U) hl hr

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
