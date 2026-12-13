module

public import Quench.Potts.CubicPowers
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two sign tests for the lowest energy band
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.ThermalTest

open Real

/-- A pair of thermal comparisons at aspect ratios 7/5 and (7/5)^2. -/
def first (r : ℝ) := exp (-(5/7)*r) - exp (-(7/5)*r)

def second (r : ℝ) :=
  exp (-(25/49)*r) - exp (-(49/25)*r) - 2.54 * first r

theorem first_continuous : Continuous first := by unfold first;fun_prop
theorem second_continuous : Continuous second := by unfold second first;fun_prop

/-- A short rational enclosure with its argument rounded to five places. -/
theorem exp_enclosure (x a b : ℝ) (ha : |x-a| ≤ 0.00001) (he : |a| ≤ 0.99)
    (hb : |(∑ m ∈ range 8, a^m / m.factorial) - b| ≤ 0.00001) :
    |exp x - b| ≤ 0.0001 := by
  have hx : x ≤ 1 := by linarith [(abs_le.mp ha).2,(abs_le.mp he).2]
  have hu : a ≤ 1 := by linarith [(abs_le.mp he).2]
  have hf := Cubic.exp_difference ((exp_le_exp.mpr hx).trans exp_one_lt_three.le)
    ((exp_le_exp.mpr hu).trans exp_one_lt_three.le)
  have he' : |a| ≤ 1 := he.trans (by norm_num)
  have hg := (exp_bound he' (show 0 < 8 by decide)).trans (mul_le_mul_of_nonneg_right
    (pow_le_one₀ (abs_nonneg _) he') (by positivity))
  have hg' : |exp a - ∑ m ∈ range 8, a^m / m.factorial| ≤ 0.00003 :=
    hg.trans (by norm_num [Nat.factorial])
  refine (abs_sub_le _ (exp a) _).trans ?_
  refine (add_le_add hf (abs_sub_le _ (∑ m ∈ range 8, a^m / m.factorial) _)).trans ?_
  linarith

theorem vacuum_bounds :
    -0.45 ≤ first (-(2*π/15)) ∧ 0.1045 ≤ second (-(2*π/15)) := by
  have h0 := abs_le.mp (exp_enclosure (-(5/7)*(-(2*π/15))) (0.29920) 1.34878
    (by rw [abs_le]; constructor <;> linarith [pi_gt_d6,pi_lt_d6])
    (by norm_num) (by norm_num [sum_range_succ,Nat.factorial]))
  have h1 := abs_le.mp (exp_enclosure (-(7/5)*(-(2*π/15))) (0.58643) 1.79756
    (by rw [abs_le]; constructor <;> linarith [pi_gt_d6,pi_lt_d6])
    (by norm_num) (by norm_num [sum_range_succ,Nat.factorial]))
  have h2 := abs_le.mp (exp_enclosure (-(25/49)*(-(2*π/15))) (0.21371) 1.23826
    (by rw [abs_le]; constructor <;> linarith [pi_gt_d6,pi_lt_d6])
    (by norm_num) (by norm_num [sum_range_succ,Nat.factorial]))
  have h3 := abs_le.mp (exp_enclosure (-(49/25)*(-(2*π/15))) (0.82100) 2.27277
    (by rw [abs_le]; constructor <;> linarith [pi_gt_d6,pi_lt_d6])
    (by norm_num) (by norm_num [sum_range_succ,Nat.factorial]))
  unfold second first
  constructor <;> linarith

theorem low_bounds :
    0.184 ≤ first (2*π/15) ∧ -0.104 ≤ second (2*π/15) := by
  have h0 := abs_le.mp (exp_enclosure (-(5/7)*(2*π/15)) (-0.29920) 0.74141
    (by rw [abs_le]; constructor <;> linarith [pi_gt_d6,pi_lt_d6])
    (by norm_num) (by norm_num [sum_range_succ,Nat.factorial]))
  have h1 := abs_le.mp (exp_enclosure (-(7/5)*(2*π/15)) (-0.58643) 0.55631
    (by rw [abs_le]; constructor <;> linarith [pi_gt_d6,pi_lt_d6])
    (by norm_num) (by norm_num [sum_range_succ,Nat.factorial]))
  have h2 := abs_le.mp (exp_enclosure (-(25/49)*(2*π/15)) (-0.21371) 0.80758
    (by rw [abs_le]; constructor <;> linarith [pi_gt_d6,pi_lt_d6])
    (by norm_num) (by norm_num [sum_range_succ,Nat.factorial]))
  have h3 := abs_le.mp (exp_enclosure (-(49/25)*(2*π/15)) (-0.82100) 0.43999
    (by rw [abs_le]; constructor <;> linarith [pi_gt_d6,pi_lt_d6])
    (by norm_num) (by norm_num [sum_range_succ,Nat.factorial]))
  unfold second first
  constructor <;> linarith

theorem first_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ first r :=
  sub_nonneg.mpr (exp_le_exp.mpr (by linarith))

theorem second_nonneg {r : ℝ} (hr : 4.6 ≤ r) : 0 ≤ second r := by
  have hb := abs_le.mp (exp_enclosure (10/49*4.6) 0.93878 2.556843
    (by norm_num) (by norm_num) (by norm_num [sum_range_succ,Nat.factorial]))
  have he : 2.54 ≤ exp (10/49*r) :=
    le_trans (show 2.54 ≤ exp (10/49*4.6) by linarith) (exp_le_exp.mpr (by linarith))
  have h : exp (-(25/49)*r) - exp (-(49/25)*r) ≥ exp (10/49*r) * first r := by
    rw [first,mul_sub,← exp_add,← exp_add,show 10/49*r + -(5/7)*r = -(25/49)*r by ring]
    exact sub_le_sub_left (exp_le_exp.mpr (by linarith)) _
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right he
    (first_nonneg (by linarith : 0 ≤ r))).trans h)

end Quench.Potts.ThermalTest
end
