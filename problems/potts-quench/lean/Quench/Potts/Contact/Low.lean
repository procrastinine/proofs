module

public import Quench.Potts.Rectangles.TorusTests

/-!
# A four-aspect comparison at the vacuum and first energy
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Contact

open Real ThermalTest

variable {a b d r x y : ℝ}

/-- After multiplying the signed difference of four heat weights by
a positive factor and reserving a fraction 1/2000 of the first term. -/
def gap (b x : ℝ) :=
  0.44 - b*exp (-(3/16)*x) + 0.9995*b^3*exp (-(37/48)*x) -
    0.44*b^4*exp (-(175/144)*x)

def Range (b : ℝ) := b ∈ Set.Icc 1.105 1.12

theorem vacuum (hb : Range b) : 0 ≤ gap b (-(2*π/15)) := by
  have h0 := abs_le.mp (exp_enclosure (-(3/16)*(-(2*π/15))) (0.07854) 1.08171
    (by rw [abs_le]; constructor <;> linarith [pi_gt_d6,pi_lt_d6])
    (by norm_num) (by norm_num [sum_range_succ,Nat.factorial]))
  have h1 := abs_le.mp (exp_enclosure (-(37/48)*(-(2*π/15))) (0.32289) 1.38111
    (by rw [abs_le]; constructor <;> linarith [pi_gt_d6,pi_lt_d6])
    (by norm_num) (by norm_num [sum_range_succ,Nat.factorial]))
  have h2 := abs_le.mp (exp_enclosure (-(175/144)*(-(2*π/15))) (0.50905) 1.66371
    (by rw [abs_le]; constructor <;> linarith [pi_gt_d6,pi_lt_d6])
    (by norm_num) (by norm_num [sum_range_succ,Nat.factorial]))
  have hp : 0 < b := lt_of_lt_of_le (by norm_num) hb.1
  have hx : 0 ≤ b-1.105 := sub_nonneg.mpr hb.1
  have hu : b-1.105 ≤ 0.015 := by linarith [hb.2]
  have he : 0 ≤ (b-1.105)^3 := by positivity
  unfold gap
  linarith only [hx,sq_nonneg (b-1.105),he,
    pow_le_pow_left₀ hx hu 2,pow_le_pow_left₀ hx hu 3,pow_le_pow_left₀ hx hu 4,
    mul_le_mul_of_nonneg_left h0.2 hp.le,
    mul_le_mul_of_nonneg_left h1.1 (show 0 ≤ b^3 by positivity),
    mul_le_mul_of_nonneg_left h2.2 (show 0 ≤ b^4 by positivity)]

theorem first (hb : Range b) : 0 ≤ gap b (2*π/15) := by
  have h0 := abs_le.mp (exp_enclosure (-(3/16)*(2*π/15)) (-0.07854) 0.92447
    (by rw [abs_le]; constructor <;> linarith [pi_gt_d6,pi_lt_d6])
    (by norm_num) (by norm_num [sum_range_succ,Nat.factorial]))
  have h1 := abs_le.mp (exp_enclosure (-(37/48)*(2*π/15)) (-0.32289) 0.72405
    (by rw [abs_le]; constructor <;> linarith [pi_gt_d6,pi_lt_d6])
    (by norm_num) (by norm_num [sum_range_succ,Nat.factorial]))
  have h2 := abs_le.mp (exp_enclosure (-(175/144)*(2*π/15)) (-0.50905) 0.60107
    (by rw [abs_le]; constructor <;> linarith [pi_gt_d6,pi_lt_d6])
    (by norm_num) (by norm_num [sum_range_succ,Nat.factorial]))
  have hp : 0 < b := lt_of_lt_of_le (by norm_num) hb.1
  have hx : 0 ≤ b-1.105 := sub_nonneg.mpr hb.1
  have hu : b-1.105 ≤ 0.015 := by linarith [hb.2]
  have he : 0 ≤ (b-1.105)^3 := by positivity
  unfold gap
  linarith only [hx,sq_nonneg (b-1.105),he,
    pow_le_pow_left₀ hx hu 2,pow_le_pow_left₀ hx hu 3,pow_le_pow_left₀ hx hu 4,
    mul_le_mul_of_nonneg_left h0.2 hp.le,
    mul_le_mul_of_nonneg_left h1.1 (show 0 ≤ b^3 by positivity),
    mul_le_mul_of_nonneg_left h2.2 (show 0 ≤ b^4 by positivity)]

end Quench.Potts.Contact
end
