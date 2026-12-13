module

public import Squeezing.ProductCostAttainment

@[expose] public section

/-!
# Scales for a product whose polarization can tend to zero
-/

noncomputable section
namespace Squeezing.Polarization
open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (compactness particles_top)
open Filter
open scoped Topology


/-- Radius in the central limit variable. The natural shear is √N/radius. -/
def radius (n : ℕ) (p : ℝ) := (p*Real.sqrt (particles n))^(1/3:ℝ)

/-- Charge shear in units of the natural scale. -/
def coordinate (n : ℕ) (p s : ℝ) := s/Real.sqrt (particles n)*radius n p

/-- Multiply the squeezing cost by this factor to get a finite nonzero optimum. -/
def factor (n : ℕ) (p : ℝ) := (p*radius n p^2)^2

def weight (x : ℝ) := 1+x^6/6

def gain (x : ℝ) := x^2/weight x

variable {m : ℕ} {b : ℝ}

theorem rad_pos (m : ℕ) (hb : 0 < b) : 0 < radius m b :=
  Real.rpow_pos_of_pos (mul_pos hb (Real.sqrt_pos.mpr (size_pos _))) _

theorem rad_cube (m : ℕ) (hb : 0 ≤ b) :
    radius m b ^ 3 = b*Real.sqrt (particles m) := by
  rw [radius,←Real.rpow_mul_natCast (by positivity),show (1/3:ℝ)*((3:ℕ):ℝ)=1 by norm_num,
    Real.rpow_one]

theorem factor_pos (m : ℕ) (hb : 0 < b) : 0 < factor m b := by
  have := rad_pos m hb
  unfold factor
  positivity

theorem factor_eq (m : ℕ) (hb : 0 ≤ b) :
    factor m b = (b*(particles m)^(1/5:ℝ))^(10/3:ℝ) := by
  have hn := size_pos m
  rw [factor,radius,Real.sqrt_eq_rpow,Real.mul_rpow hb (by positivity),
    Real.mul_rpow hb (by positivity),←Real.rpow_mul hn.le,←Real.rpow_mul hn.le,
    mul_pow,mul_pow,mul_pow,←Real.rpow_mul_natCast hb,←Real.rpow_mul_natCast hn.le,
    ←Real.rpow_mul_natCast hb,←Real.rpow_mul_natCast hn.le,←Real.rpow_natCast b 2,
    ←mul_assoc,←Real.rpow_add' hb (by norm_num)]
  norm_num

theorem weight_eq (m : ℕ) (hb : 0 ≤ b) (t : ℝ) :
    weight (coordinate m b t) = 1+Diffusive.cubic m b t := by
  have hn := size_pos m
  have hv := congrArg (fun x : ℝ => x^2) (rad_cube m hb)
  rw [←pow_mul,mul_pow,Real.sq_sqrt hn.le] at hv
  rw [weight,coordinate,mul_pow,div_pow,show Real.sqrt (particles m)^6 = particles m^3 by
    rw [show 6=2*3 by rfl, pow_mul,Real.sq_sqrt hn.le],hv,Diffusive.cubic]
  field_simp

theorem one_le_weight (x : ℝ) : 1 ≤ weight x := le_add_of_nonneg_right (by positivity)

theorem weight_pos (x : ℝ) : 0 < weight x := zero_lt_one.trans_le (one_le_weight x)

theorem gain_nonneg (x : ℝ) : 0 ≤ gain x := div_nonneg (sq_nonneg _) (weight_pos _).le

theorem bound (x : ℝ) : |x| /Real.sqrt (weight x) ≤ 3 := by
  have hw := weight_pos x
  rw [div_le_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hw.le,weight]
  nlinarith only [sq_nonneg (x^2-1),sq_nonneg (x*(x^2-1)),sq_nonneg x]

end Squeezing.Polarization
