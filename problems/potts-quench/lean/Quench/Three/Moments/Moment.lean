module

public import Quench.Kubo.Evolution
public import Quench.Three.Response.Length

/-!
# A thermal partition estimate at one marked site
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Matrix Spectral Real
open scoped Matrix.Norms.Operator

/-- The moment bound is in units fixed by a zero-field square. Only
real fields appear, with the same thermal length throughout the
whole family of spatial circumferences. -/
def PointExponential (f : Colour → ℝ) : Prop :=
  ∃ s C : ℝ, 0 < s ∧ 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ β : ℝ, |velocity ell*β-N| ≤ 1 →
    ∀ L : ℕ, N ≤ L → ∀ j : Fin L, ∀ y : ℝ, |y| ≤ s →
      trace (NormedSpace.exp (β • ((L * bulkEnergy Colour) •
        (1 : Matrix (Fin L → Colour) (Fin L → Colour) ℝ) - H (finRotate L)) +
          (y / √(SpinTorus.meanSpin normalization f N)) • Twist.site j f)) ≤
        C * trace (Kubo.heatMatrix Colour L β)

end Quench.Potts.Three.Magnetic
end
