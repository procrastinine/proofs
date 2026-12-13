module

public import Quench.Rapidities.Density

/-!
# Conventions for the critical convolution and the isotropic kernel
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

/-- The Poisson kernel of the upper half-plane at height `a`. -/
def rational (a x : ℝ) := a/(π*(a^2+x^2))

/-- In the critical regime the resolvent is obtained from a single
nonnegative kernel by smoothing with the thermodynamic density. -/
def smoothing (P : ℝ → ℝ) (x : ℝ) := ∫ y, density (x-y) * P y

end Quench.Bethe
end
