import Kpz.Profile.WaveSquareUnitEdge

/-!
# Evaluating a horizontal or vertical auxiliary edge
-/

noncomputable section

open Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical.Replacement

open Square Square.Disk Square.Disk.Table

def rail {n : ℕ} (e : Bool) (B : Edge n) (z : ℂ) : Operator n :=
  if e then (value B (conj (1+z)))ᴴ else value B (-1-z)

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical.Replacement
