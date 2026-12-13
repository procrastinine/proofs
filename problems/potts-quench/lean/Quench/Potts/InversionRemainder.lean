module

public import Quench.Potts.Rectangles.ProjectedTrace

/-!
# The finite-ring inversion error

The arguments of the two transfers can vary independently.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Matrix

/-- Error in inverting the second transfer with the transpose of the first. -/
def remainder (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) {K : Type*} [CommRing K]
    (u r : K) : Matrix (Fin n → C) (Fin n → C) K :=
  (transfer C (finRotate n) u)ᵀ * transfer C (finRotate n) r - 1

theorem remainder_transpose (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ)
    {K : Type*} [CommRing K] (u r : K) :
    (remainder C n u r)ᵀ = remainder C n r u := by
  simp [remainder, Matrix.transpose_mul]

end Quench.Potts
end
