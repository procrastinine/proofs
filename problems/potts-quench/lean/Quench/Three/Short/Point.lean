module

public import Quench.Three.Spin.ThreePoint

/-!
# A contact estimate integrable along a single row

At fixed aspect ratio it suffices to bound square moments for
all block lengths. Shortening the longer period and applying the
axis estimate in both orientations then gives a power smaller
than one in the larger circular displacement.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open SpinTorus FK Spectral Real
open scoped Classical

variable {f : Colour → ℝ} {N m n j : ℕ} {u B C : ℝ}


def ShortSquare (f : Colour → ℝ) : Prop :=
  ∀ u : ℝ, 59/60 < u → u < 1 → ∃ C : ℝ, 0 < C ∧ ∀ (N j : ℕ), 0 < j → j ≤ N →
    moment normalization f N N j ≤ C * ((N:ℝ)/j)^u * meanSpin normalization f N

end Quench.Potts.Three.Magnetic
end
