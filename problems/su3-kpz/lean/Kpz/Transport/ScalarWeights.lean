import Kpz.Transport.ScalarGap

/-! # The two normalization equations

We write `D = x⁶` and `L = y³`. This keeps the equations for the two weights rational.
The physical parametrization below uses `t = log (1/D)`.
-/

noncomputable section
open Filter Topology
namespace Kpz.Transport.Scalar

def outerMass (x : ℝ) := x ^ 4 - x ^ 12
def middleMass (x y : ℝ) := (3 / 2 : ℝ) * ((y ^ 4)⁻¹ - x ^ 4)
def slowFactor (x y : ℝ) := x ^ 2 / y ^ 6
def slope (x y : ℝ) := 3 * (1 - x ^ 2 * y ^ 2) - slowFactor x y * middleMass x y
def amplitude (x y : ℝ) :=
  (2 - 256 * (x ^ 2 * y ^ 9) - slowFactor x y * (1 - (y ^ 9)⁻¹ - outerMass x)) / slope x y
def slowMass (x y : ℝ) :=
  1 - (y ^ 9)⁻¹ - amplitude x y * middleMass x y - outerMass x
def beta (x y : ℝ) := x ^ 6 / y ^ 6 * slowMass x y

lemma charge_normalization (x y : ℝ) :
    slowMass x y + (y ^ 9)⁻¹ + amplitude x y * middleMass x y + outerMass x = 1 := by
  unfold slowMass
  ring

lemma current_normalization {x y : ℝ} (hs : slope x y ≠ 0) :
    beta x y + 256 * y ^ 9 * x ^ 6 +
      3 * amplitude x y * (x ^ 4 - x ^ 6 * y ^ 2) + 2 * (1 - x ^ 4) = 2 := by
  have h : amplitude x y * slope x y =
      2 - 256 * (x ^ 2 * y ^ 9) - slowFactor x y * (1 - (y ^ 9)⁻¹ - outerMass x) :=
    div_mul_cancel₀ _ hs
  unfold beta slowMass
  unfold slope slowFactor at h
  linear_combination (x ^ 4) * h

def rootD (t : ℝ) := Real.exp (-(1/6 : ℝ) * t)
def rootL (t : ℝ) := t ^ (1/3 : ℝ)

lemma rootD_pos (t : ℝ) : 0 < rootD t := Real.exp_pos _

lemma rootL_cube {t : ℝ} (ht : 0 ≤ t) : rootL t ^ 3 = t := by
  unfold rootL
  rw [← Real.rpow_mul_natCast ht]
  norm_num

lemma rootD_six (t : ℝ) : rootD t ^ 6 = Real.exp (-t) := by
  rw [rootD, ← Real.exp_nat_mul]
  congr 1; ring

lemma rootL_tendsto : Tendsto rootL atTop atTop :=
  tendsto_rpow_atTop (by norm_num : 0 < (1/3 : ℝ))

lemma rootD_mul_rootL_pow (n : ℕ) :
    Tendsto (fun t => rootD t * rootL t ^ n) atTop (𝓝 0) := by
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((1/3 : ℝ) * n) (1/6) (by norm_num)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [rootD, rootL, ← Real.rpow_mul_natCast ht, mul_comm]

lemma rootD_tendsto : Tendsto rootD atTop (𝓝 0) := by simpa using rootD_mul_rootL_pow 0

lemma rootD_sq_mul_rootL_pow (n : ℕ) :
    Tendsto (fun t => rootD t ^ 2 * rootL t ^ n) atTop (𝓝 0) := by
  simpa only [zero_mul, sq, mul_assoc] using rootD_tendsto.mul (rootD_mul_rootL_pow n)

lemma inv_rootL_pow {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun t => (rootL t ^ n)⁻¹) atTop (𝓝 0) :=
  (rootL_tendsto.atTop_pow₀ hn).inv_tendsto_atTop

lemma outerMass_tendsto : Tendsto (fun t => outerMass (rootD t)) atTop (𝓝 0) := by
  simpa [outerMass] using (rootD_tendsto.pow 4).sub (rootD_tendsto.pow 12)

lemma middleMass_tendsto : Tendsto (fun t => middleMass (rootD t) (rootL t)) atTop (𝓝 0) := by
  simpa [middleMass] using (((inv_rootL_pow (n := 4) (by decide)).sub (rootD_tendsto.pow 4)).const_mul (3/2 : ℝ))

lemma slowFactor_tendsto : Tendsto (fun t => slowFactor (rootD t) (rootL t)) atTop (𝓝 0) := by
  simpa [slowFactor, div_eq_mul_inv] using (rootD_tendsto.pow 2).mul (inv_rootL_pow (n := 6) (by decide))

lemma slope_tendsto : Tendsto (fun t => slope (rootD t) (rootL t)) atTop (𝓝 3) := by
  have ha := ((tendsto_const_nhds (x := (1:ℝ))).sub (rootD_sq_mul_rootL_pow 2)).const_mul 3
  simpa [slope, Function.const_def, Pi.sub_def, Pi.mul_def] using ha.sub (slowFactor_tendsto.mul middleMass_tendsto)

lemma amplitude_tendsto : Tendsto (fun t => amplitude (rootD t) (rootL t)) atTop (𝓝 (2/3)) := by
  have h := ((tendsto_const_nhds (x := (2 : ℝ))).sub ((rootD_sq_mul_rootL_pow 9).const_mul 256)).sub
    (slowFactor_tendsto.mul (((tendsto_const_nhds (x := (1 : ℝ))).sub (inv_rootL_pow (n := 9) (by decide))).sub outerMass_tendsto))
  simpa [amplitude, Pi.div_def] using h.div slope_tendsto (by norm_num)

lemma slowMass_tendsto : Tendsto (fun t => slowMass (rootD t) (rootL t)) atTop (𝓝 1) := by
  simpa [slowMass] using ((((tendsto_const_nhds (x := (1:ℝ))).sub (inv_rootL_pow (n := 9) (by decide))).sub
    (amplitude_tendsto.mul middleMass_tendsto)).sub outerMass_tendsto)

end Kpz.Transport.Scalar
