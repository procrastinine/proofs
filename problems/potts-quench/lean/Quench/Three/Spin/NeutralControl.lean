module

public import Quench.Three.Spin.Rotatable

/-!
# Rotated spectral tables of a neutral mark
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Real Modular

/-- The two orientations of a neutral measurement may differ. Table v
belongs to the unrotated cylinder, while table w j describes its rotation
at a circumference j+1 times as large. -/
structure NeutralControl (v : Weights) (w : ℕ → Weights) (u : ℝ) : Prop extends Rotatable v w u where
  symmetric : ∀ a b, v (a,b) = v (b,a)
  symmetric_rot : ∀ j a b, w j (a,b) = w j (b,a)
  support : ∀ a : Label, ¬a.Neutral → v (origin,a) = 0
  hole : ∀ m, v (origin,⟨0,1,m⟩) = 0 ∧ v (origin,⟨0,m,1⟩) = 0

end Quench.Potts.Three.Magnetic
end
