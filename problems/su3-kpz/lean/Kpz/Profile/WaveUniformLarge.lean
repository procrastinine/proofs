module

public import Kpz.Profile.WaveUniformArithmetic
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Elementary bounds at the specified dimension

The threshold is handled through a logarithm. The estimates use
monotonicity of real powers and elementary exponential bounds.
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology

namespace Kpz.Profile.UniformColour

namespace Certificate

variable {d n : ℝ}


lemma log_ten_lower : 2.3 ≤ log 10 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<(1.014:ℝ)^16)
    (show (1.014:ℝ)^16 ≤ 5/4 by norm_num)
  rw [Real.log_pow] at h
  have ht := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<1.014)
  rw [show (10:ℝ) = 2^3*(5/4) by norm_num,Real.log_mul (by norm_num)
    (by norm_num),Real.log_pow]
  norm_num at h ht ⊢
  linarith only [h,ht,Real.log_two_gt_d9]

lemma log_ten_upper : log 10 ≤ 2.303 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<5/4)
    (show (5:ℝ)/4 ≤ (1.001745:ℝ)^128 by norm_num)
  rw [Real.log_pow] at h
  have ht := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.001745)
  rw [show (10:ℝ) = 2^3*(5/4) by norm_num,Real.log_mul (by norm_num)
    (by norm_num),Real.log_pow]
  norm_num at h ht ⊢
  linarith only [h,ht,Real.log_two_lt_d9]

/-- The logarithmic form of a threshold allows comparisons with fractional powers. -/
structure Threshold (N : ℕ) (d : ℝ) : Prop where
  positive : 0 < d
  height : (N:ℝ) * log 10 ≤ log d

abbrev Large (d : ℝ) := Threshold 250 d
abbrev Wide (d : ℝ) := Threshold 400 d
abbrev Precise (d : ℝ) := Threshold 768 d

variable {N m : ℕ}

theorem Threshold.of_nat (hm : 10 ^ N ≤ m) : Threshold N (m:ℝ) := by
  have hh : (10:ℝ) ^ N ≤ (m:ℝ) := by exact_mod_cast hm
  have hp := pow_pos (by norm_num : (0:ℝ) < 10) N
  have hl := Real.log_le_log hp hh
  rw [Real.log_pow] at hl
  exact ⟨hp.trans_le hh, hl⟩

theorem Threshold.mono (hd : Threshold N d) (h : d ≤ n) : Threshold N n :=
  ⟨hd.positive.trans_le h, hd.height.trans (Real.log_le_log hd.positive h)⟩

theorem Threshold.weaken (hd : Threshold N d) (h : m ≤ N) : Threshold m d :=
  ⟨hd.positive, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 10))).trans hd.height⟩

theorem Threshold.power (hd : Threshold N d) (p : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (h : (p:ℝ) ≤ (N:ℝ)*a) : (10:ℝ)^p ≤ d^a := by
  have h₀ := hd.positive
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_rpow h₀]
  linarith only [mul_le_mul_of_nonneg_right h (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 10)),
    mul_le_mul_of_nonneg_left hd.height ha]

lemma Threshold.one (hd : Threshold N d) : 1 ≤ d := by
  have h := hd.power 0 (a := 1) (by norm_num) (by simp)
  rwa [pow_zero, Real.rpow_one] at h

lemma Large.log_bound (hd : Large d) : 575 ≤ log d := by
  have ht := hd.height
  norm_num at ht
  linarith only [ht,log_ten_lower]

lemma Large.ten (hd : Large d) : 10 ≤ d := by
  have h := hd.power 1 (a := 1) (by norm_num) (by norm_num)
  rwa [pow_one, Real.rpow_one] at h

def middleStep (n : ℝ) := n^(-(1/2:ℝ))
def longStep (d : ℝ) := d^(-(1/27:ℝ))
def length (d : ℝ) := d^(1/9:ℝ)
def lengthBound (L : ℝ) := (10:ℝ)^11*(1+L)

lemma longStep_length (hd : 0 ≤ d) : length d ^ (-(1/3:ℝ)) = longStep d := by
  rw [length, ← Real.rpow_mul hd]
  norm_num [longStep]

lemma length_ninth (hd : 0 ≤ d) : length d ^ 9 = d := by
  rw [length, ← Real.rpow_mul_natCast hd]
  norm_num

lemma Large.shift_range (hd : Large d) : 0 < longStep d ∧ longStep d ≤ 1/10^9 := by
  have hp := hd.positive
  refine ⟨by unfold longStep; positivity,?_⟩
  rw [longStep,Real.rpow_neg hp.le,one_div ((10:ℝ)^9)]
  exact inv_anti₀ (by positivity) (hd.power 9 (a := 1/27) (by norm_num) (by norm_num))

/-- The spatial accuracy which also controls the two Fourier tests. -/
def radius (d : ℝ) := d^(-(1/64:ℝ))

lemma Wide.radius_bound (hd : Wide d) : radius d ≤ 1/10^6 := by
  rw [radius, Real.rpow_neg hd.positive.le, one_div ((10:ℝ)^6)]
  exact inv_anti₀ (by positivity) (hd.power 6 (a := 1/64) (by norm_num) (by norm_num))

lemma Precise.radius_bound (hd : Precise d) : radius d ≤ 1/10^12 := by
  rw [radius, Real.rpow_neg hd.positive.le, one_div ((10:ℝ)^12)]
  exact inv_anti₀ (by positivity) (hd.power 12 (a := 1/64) (by norm_num) (by norm_num))

end Certificate

end Kpz.Profile.UniformColour
