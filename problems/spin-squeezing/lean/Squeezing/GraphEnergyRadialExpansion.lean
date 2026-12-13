module

public import Squeezing.GraphEnergyRadialSlope

@[expose] public section

/-!
# A uniform error bound for linearizing the fluctuation equation
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open Layer.Thermal
variable {x y a b : ℝ}

variable {u m ε L : ℝ}

theorem drift_taylor (hm : Ordered u m) (x : ℝ) :
    |u*x - radialH u x - gapSlope u m*(x-m^2)| ≤ 8*u^4*(x-m^2)^2 := by
  have hh := a_kernel.expand (show 0 ≤ 4*u^2*m^2 by positivity) (4*u^2*x)
  have he := ordered_value hm
  rw [radialH] at he
  rw [radialH,←ordered_slope hm,abs_le]
  rw [abs_le] at hh
  constructor <;> linarith only [he,hh.1,hh.2]

theorem diffusion_taylor (hm : Ordered u m) (x : ℝ) :
    |radialB u x - gapSlope u m * lengthVariance u m| ≤
      2*u*|x-m^2| + 8*u^3*(x-m^2)^2 := by
  have hu := hm.positive
  have hh := b_kernel.expand (show 0 ≤ 4*u^2*m^2 by positivity) (4*u^2*x)
  have he := b_kernel.tangent_bound (4*u^2*m^2)
  have hx : |(4*u^2*x - 4*u^2*m^2)*tangent bSlope (4*u^2*m^2)| ≤ 4*u^2*|x-m^2| := by
    rw [←mul_sub,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*u^2)]
    exact mul_le_of_le_one_right (by positivity) he
  rw [slope_ratio hm,radialB,radialB,←sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*u),
    div_le_iff₀ (by positivity : 0 < 2*u),abs_le]
  rw [abs_le] at hh hx
  constructor <;> linarith only [hh.1,hh.2,hx.1,hx.2]

def expansionCost (u : ℝ) := 8*u^4 + 2*u + 8*u^3

theorem coefficient_error (hm : Ordered u m) (hp : 0 < ε) (hl : ε ≤ 1)
    (hy : x-m^2 = ε*y) :
    |u*x-radialH u x-ε*gapSlope u m*y| +
      ε*|radialB u x-gapSlope u m*lengthVariance u m| ≤
        ε^2 * expansionCost u * (1+y^2) := by
  have hu := hm.positive
  have hA := drift_taylor hm x
  rw [hy,mul_left_comm (gapSlope u m) ε,←mul_assoc ε (gapSlope u m)] at hA
  have hB := diffusion_taylor hm x
  rw [hy,abs_mul,abs_of_pos hp] at hB
  refine (add_le_add hA (mul_le_mul_of_nonneg_left hB hp.le)).trans ?_
  have he : |y| ≤ 1+y^2 := by linarith only [sq_nonneg (|y|-1),sq_abs y,sq_nonneg y]
  rw [expansionCost]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 2*u*ε^2 by positivity),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ ε^2*u^3*y^2 by positivity),
    show 0 ≤ ε^2*u^4 by positivity,show 0 ≤ ε^2*u^3 by positivity]

theorem linearization (hm : Ordered u m) (hp : 0 < ε) (hl : ε ≤ 1)
    (hy : x-m^2 = ε*y) (ha : |a| ≤ L) (hb : |b| ≤ L) :
    |((u*x-radialH u x)*a - ε*radialB u x*b) -
      ε*gapSlope u m*(y*a-lengthVariance u m*b)| ≤
      ε^2 * expansionCost u * (1+y^2)*L := by
  rw [show ((u*x-radialH u x)*a - ε*radialB u x*b) -
      ε*gapSlope u m*(y*a-lengthVariance u m*b) =
        (u*x-radialH u x-ε*gapSlope u m*y)*a -
          ε*(radialB u x-gapSlope u m*lengthVariance u m)*b by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul _ b,abs_mul ε,abs_of_pos hp]
  refine (add_le_add (mul_le_mul_of_nonneg_left ha (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hb (by positivity))).trans ?_
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (coefficient_error hm hp hl hy) ((abs_nonneg _).trans ha)


end Squeezing.GraphEnergy.Radial
