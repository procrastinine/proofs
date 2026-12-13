module

public import Kpz.Profile.WaveSquareInvolution
public import Kpz.Profile.WaveSquareCorrection

/-!
# The two directions of the square and the spectral anchor

After rescaling the rectangle, the two incoming linear multipliers
have different constant terms. Their only contributions to the sum of
the two drifts are commutators with the projection defect. They
therefore disappear on averaging, with no change to the square time.
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.UniformColour.Certificate.Square.Cauchy

open Schur

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

def affine (a : ℂ) (Z : R) := a • (1:R) + Z

lemma principal_shift (a : ℂ) (Z p : R) :
    principal (affine a Z) p =
      (1/4:ℂ) • bracket (reflect p * Z * reflect p) Z -
        a • bracket (p * (1 - p)) Z := by
  simp only [principal,affine,reflect,bracket,add_mul,mul_add,mul_sub,sub_mul,
    mul_smul_comm,smul_mul_assoc,mul_one,one_mul,mul_assoc]
  module

lemma small_shift (d : ℕ) (a : ℂ) (Z p : R) :
    small d (affine a Z) p =
      (weight d / 4) • bracket (bracket (reflect p) Z) Z := by
  simp only [small,affine,reflect,bracket,add_mul,mul_add,mul_sub,sub_mul,
    mul_smul_comm,smul_mul_assoc,mul_one,one_mul,mul_assoc]
  module

variable [StarRing R]

def combined (d : ℕ) (a b : ℂ) (Z p : R) :=
  (2:ℂ) • ((principal (affine a Z) p + small d (affine a Z) p) +
    (-principal (affine b (star Z)) p + small d (affine b (star Z)) p))

def remainder (a b : ℂ) (Z D : R) :=
  (2:ℂ) • (b • bracket D (star Z) - a • bracket D Z)

variable [NormedAlgebra ℝ R] [IsScalarTower ℝ ℂ R]

theorem balance (d : ℕ) (a b : ℂ) (Z p : R) :
    combined d a b Z p =
      flow Z (reflect p) + correction (reflect p) Z d + remainder a b Z (p*(1-p)) := by
  simp only [combined,principal_shift,small_shift,remainder,flow,correction]
  have hr (r : ℝ) (Y : R) : r • Y = (r:ℂ) • Y := by
    simpa only [Complex.real_smul,mul_one,one_smul] using (smul_assoc r (1:ℂ) Y).symm
  simp only [hr]
  push_cast
  simp only [weight,div_eq_mul_inv,mul_inv,inv_pow]
  module

end Kpz.Profile.UniformColour.Certificate.Square.Cauchy
