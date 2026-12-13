import Kpz.Profile.ScatterFusionAlgebra

/-!
# Adjacent radii from the limiting coefficients

At the edge of the strip a linear combination of the identity and
the odd coefficient determines a new difference of spins. Together
with the original sum it gives two Hermitian factors whose quadratic
radii differ by one.
-/

noncomputable section

open Matrix
open scoped ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {Z H : Matrix ι ι ℂ} {r : ℝ}

def adjacentDifference (Z H : Matrix ι ι ℂ) (r : ℝ) :=
  Ring.inverse Z * ((2 * (r:ℂ)) • 1 + H)

def largerSpin (Z H : Matrix ι ι ℂ) (r : ℝ) :=
  (1/2:ℂ) • (Z + adjacentDifference Z H r)

def smallerSpin (Z H : Matrix ι ι ℂ) (r : ℝ) :=
  (1/2:ℂ) • (Z - adjacentDifference Z H r)

lemma adjacent_sum (Z H : Matrix ι ι ℂ) (r : ℝ) :
    largerSpin Z H r + smallerSpin Z H r = Z := by
  rw [largerSpin, smallerSpin]
  module

lemma adjacent_left (hu : IsUnit Z) (H : Matrix ι ι ℂ) (r : ℝ) :
    Z * adjacentDifference Z H r = (2 * (r:ℂ)) • 1 + H := by
  rw [adjacentDifference, ← Matrix.mul_assoc, Ring.mul_inverse_cancel _ hu, Matrix.one_mul]

lemma adjacent_right (hu : IsUnit Z) (hh : Z*H = -(H*Z)) (r : ℝ) :
    adjacentDifference Z H r * Z = (2 * (r:ℂ)) • 1 - H := by
  apply hu.mul_left_cancel
  rw [← Matrix.mul_assoc, adjacent_left hu, Matrix.add_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, hh, sub_neg_eq_add]

lemma adjacent_star (hu : IsUnit Z) (hh : Z*H = -(H*Z)) (hz : Zᴴ = Z) (ha : Hᴴ = -H)
    (r : ℝ) : (adjacentDifference Z H r)ᴴ = adjacentDifference Z H r := by
  apply hu.mul_right_cancel
  have he := congrArg Matrix.conjTranspose (adjacent_left hu H r)
  rw [conjTranspose_mul, hz, conjTranspose_add, conjTranspose_smul, conjTranspose_one, ha,
    Complex.star_def, map_mul, map_ofNat, Complex.conj_ofReal, ← sub_eq_add_neg] at he
  exact he.trans (adjacent_right hu hh r).symm

lemma adjacent_square (hu : IsUnit Z) (hh : Z*H = -(H*Z))
    (hs : H * H = -((Z * Z - 1) * (((2 * (r : ℂ))^2) • 1 - Z * Z))) :
    adjacentDifference Z H r * adjacentDifference Z H r =
      ((2 * (r:ℂ))^2 + 1) • 1 - Z * Z := by
  apply hu.mul_left_cancel
  apply hu.mul_right_cancel
  rw [← Matrix.mul_assoc, adjacent_left hu, Matrix.mul_assoc, adjacent_right hu hh]
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, hs, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  module

lemma adjacent_hermitian (hu : IsUnit Z) (hh : Z*H = -(H*Z))
    (hz : Zᴴ = Z) (ha : Hᴴ = -H) (r : ℝ) :
    (largerSpin Z H r)ᴴ = largerSpin Z H r ∧
    (smallerSpin Z H r)ᴴ = smallerSpin Z H r := by
  simp only [largerSpin, smallerSpin, conjTranspose_smul, conjTranspose_add,
    conjTranspose_sub, adjacent_star hu hh hz ha, hz, Complex.star_def,
    map_div₀, map_one, map_ofNat, and_self]

lemma adjacent_squares (hu : IsUnit Z) (hh : Z*H = -(H*Z))
    (hs : H * H = -((Z * Z - 1) * (((2 * (r : ℂ))^2) • 1 - Z * Z))) :
    largerSpin Z H r * largerSpin Z H r = ((r:ℂ) - 1/2 + 1)^2 • 1 ∧
    smallerSpin Z H r * smallerSpin Z H r = ((r:ℂ) - 1/2)^2 • 1 := by
  simp only [largerSpin, smallerSpin, smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, adjacent_left hu, adjacent_right hu hh,
    adjacent_square hu hh hs]
  constructor <;> module

lemma adjacent_product (hu : IsUnit Z) (hh : Z*H = -(H*Z))
    (hs : H * H = -((Z * Z - 1) * (((2 * (r : ℂ))^2) • 1 - Z * Z))) :
    largerSpin Z H r * smallerSpin Z H r = -(fusionEven Z r 0 1 + fusionOdd Z H 0) := by
  simp only [largerSpin, smallerSpin, smul_mul_smul_comm, Matrix.add_mul, Matrix.mul_sub,
    adjacent_left hu, adjacent_right hu hh, adjacent_square hu hh hs, fusionEven, fusionOdd]
  push_cast
  module

end Kpz.Profile.Scatter
