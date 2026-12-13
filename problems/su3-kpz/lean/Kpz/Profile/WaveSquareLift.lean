module

public import Kpz.Profile.WaveSquareFlagPair

/-!
# Partial inverses and support projections

The least-norm preimage under the projection between two planes is
supported on those planes. Restricting it to the output plane gives
the identity less the projection onto the intersection with the
kernel. Its adjoint gives the inverse on the image in the other
direction.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

variable {d n p k : ℕ}
  {E : Matrix (Fin d) (Fin n) ℂ} {M : Matrix (Fin d) (Fin p) ℂ}
  {X : Matrix (Fin d) (Fin k) ℂ}

lemma nested_plane (hs : plane E * M = M) : plane E * plane M = plane M := by
  change plane E * (M * Mᴴ) = M * Mᴴ
  rw [← Matrix.mul_assoc,hs]

lemma nested_plane' (hs : plane E * M = M) : plane M * plane E = plane M := by
  have he := congrArg Matrix.conjTranspose (nested_plane hs)
  rwa [conjTranspose_mul,plane_star,plane_star] at he

lemma plane_sq (he : Eᴴ * E = 1) : plane E * plane E = plane E :=
  nested_plane (plane_self he)

lemma annihilates (h : Eᴴ * M = 0) : plane E * plane M = 0 := by
  rw [plane,plane,← Matrix.mul_assoc,Matrix.mul_assoc E Eᴴ M,h,Matrix.mul_zero,Matrix.zero_mul]

lemma inverse_image (he : Eᴴ * E = 1) (hm : Mᴴ * M = 1) :
    plane E * inverseOn (plane E) (plane M) = inverseOn (plane E) (plane M) := by
  rw [inverse_formula hm,← Matrix.mul_assoc,← Matrix.mul_assoc,plane_self he]

lemma inverse_support (E : Matrix (Fin d) (Fin n) ℂ) (hm : Mᴴ * M = 1) :
    inverseOn (plane E) (plane M) * plane M = inverseOn (plane E) (plane M) := by
  rw [inverse_formula hm,plane,← Matrix.mul_assoc,Matrix.mul_assoc _ Mᴴ M,hm,Matrix.mul_one]

lemma inverse_recovers (hm : Mᴴ * M = 1) (ha : ((Eᴴ*M)ᴴ * (Eᴴ*M)).PosDef) :
    plane M * inverseOn (plane E) (plane M) = plane M := by
  have hu := isUnit_iff_ne_zero.mpr
    ((posSemidef_conjTranspose_mul_self _).posDef_iff_det_ne_zero.mp ha)
  have he : Mᴴ * E * dual (Eᴴ * M) = 1 := by
    rw [dual,← Matrix.mul_assoc,← conjTranspose_conjTranspose E,← conjTranspose_mul]
    simpa only [conjTranspose_conjTranspose] using Matrix.mul_nonsing_inv _ hu
  rw [inverse_formula hm,plane,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc M Mᴴ E,Matrix.mul_assoc M (Mᴴ * E),he,Matrix.mul_one]

lemma inverse_lifts (hm : Mᴴ * M = 1) (ha : ((Eᴴ*M)ᴴ * (Eᴴ*M)).PosDef) :
    (inverseOn (plane E) (plane M))ᴴ * plane M = plane M := by
  have he := congrArg Matrix.conjTranspose (inverse_recovers hm ha)
  rwa [conjTranspose_mul,plane_star] at he

lemma inverse_restrict (E : Matrix (Fin d) (Fin n) ℂ) (hm : Mᴴ * M = 1) :
    inverseOn (plane E) (plane M) * plane E = plane E - window E M := by
  rw [inverse_formula hm,window,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,plane,sub_sub_cancel]
  rw [Angular.colSpace,dual,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

lemma inverse_adjoint_support (he : Eᴴ * E = 1) (hm : Mᴴ * M = 1) :
    (inverseOn (plane E) (plane M))ᴴ * plane E = (inverseOn (plane E) (plane M))ᴴ := by
  have h := congrArg Matrix.conjTranspose (inverse_image he hm)
  rwa [conjTranspose_mul,plane_star] at h

lemma inverse_adjoint_image (E : Matrix (Fin d) (Fin n) ℂ) (hm : Mᴴ * M = 1) :
    plane M * (inverseOn (plane E) (plane M))ᴴ = (inverseOn (plane E) (plane M))ᴴ := by
  have h := congrArg Matrix.conjTranspose (inverse_support E hm)
  rwa [conjTranspose_mul,plane_star] at h

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
