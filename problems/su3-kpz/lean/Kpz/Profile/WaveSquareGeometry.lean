module

public import Kpz.Profile.WaveSquarePrices
public import Kpz.Profile.WaveUniformMix

/-!
# From a rectangle to spectral coordinates on the square

For a rectangle with sides s and t, a change of variables reduces the
comparison to a square with side √(st). The change moves the spectral
evaluation point by a factor (s/t)^(1/4). The estimates below use the
original clock step as a lower bound on the inverse cube root of the new side.
-/

@[expose] public section

noncomputable section

open Real Set Metric

namespace Kpz.Profile.UniformColour.Certificate.Square

def side (u x : ℝ) : ℝ := √(Clock.left u x * Clock.right u x)

def scale (u x : ℝ) : ℝ := (Clock.left u x / Clock.right u x)^(1/4:ℝ)

def step (u x : ℝ) : ℝ := side u x ^ (-(1/3:ℝ))

variable {u d x : ℝ}

/-- The smaller upper bound on x is needed only in the continuation step. -/
structure Geometry (u x : ℝ) : Prop where
  atZero : 0 ≤ x
  upper : x ≤ 5
  positive : 0 < u
  small : u ≤ 1 / 10^8

lemma geometry (hd : Large d) (hx : x ∈ Icc (0:ℝ) 5)
    (hu : u ∈ Icc (longStep d) (longStep d * √3)) : Geometry u x := by
  refine ⟨hx.1,hx.2,hd.shift_range.1.trans_le hu.1,hu.2.trans ?_⟩
  have h₃ : √3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hb := mul_le_mul hd.shift_range.2 h₃ (Real.sqrt_nonneg _) (by norm_num)
  exact hb.trans (by norm_num)

lemma Geometry.skew (h : Geometry u x) : x*u/2 ∈ Icc (0:ℝ) (1/10^7) := by
  obtain ⟨hx,hy,hu,hv⟩ := h
  exact ⟨by positivity,by linarith only [mul_le_mul hy hv hu.le (by norm_num)]⟩

lemma Geometry.lengths (h : Geometry u x) :
    0 < Clock.right u x ∧ Clock.right u x ≤ Clock.left u x := by
  have hu := h.positive
  unfold Clock.left Clock.right
  constructor
  · exact div_pos (by linarith only [h.skew.2]) (by positivity)
  exact div_le_div_of_nonneg_right (by linarith only [h.skew.1]) (by positivity)

lemma Geometry.ratio (h : Geometry u x) :
    1 ≤ Clock.left u x / Clock.right u x ∧
    Clock.left u x / Clock.right u x ≤ 1 + (x+0.000004)*u := by
  refine ⟨(one_le_div h.lengths.1).mpr h.lengths.2,?_⟩
  rw [div_le_iff₀ h.lengths.1, Clock.left, Clock.right, ← mul_div_assoc]
  have hu := h.positive
  apply div_le_div_of_nonneg_right _ (by positivity)
  have ht := mul_le_mul h.skew.2
    (show x+0.000004 ≤ 6 by linarith only [h.upper])
    (by linarith only [h.atZero]) (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_right ht hu.le,hu]

lemma Geometry.scale_bounds (h : Geometry u x) : 1 ≤ scale u x ∧ scale u x ≤ 1.01 := by
  refine ⟨Real.one_le_rpow h.ratio.1 (by norm_num),?_⟩
  apply le_trans (Real.rpow_le_self_of_one_le h.ratio.1 (by norm_num : (1:ℝ)/4 ≤ 1))
  apply h.ratio.2.trans
  linarith only [mul_le_mul (show x+0.000004 ≤ 6 by linarith only [h.upper])
    h.small h.positive.le (by norm_num)]

lemma Geometry.log_scale (h : Geometry u x) : log (scale u x) ≤ (x/4+0.000001)*u := by
  have hp := zero_lt_one.trans_le h.ratio.1
  rw [scale, Real.log_rpow hp]
  linarith only [Real.log_le_sub_one_of_pos hp,h.ratio.2]

lemma Geometry.side_positive (h : Geometry u x) : 0 < side u x :=
  Real.sqrt_pos_of_pos (mul_pos (h.lengths.1.trans_le h.lengths.2) h.lengths.1)

lemma Geometry.side_upper (h : Geometry u x) : side u x ≤ 1/u^3 := by
  have hu := h.positive
  rw [side, Real.sqrt_le_iff, Clock.left, Clock.right, div_pow, one_pow, div_mul_div_comm,
    ← pow_two]
  refine ⟨by positivity,div_le_div_of_nonneg_right ?_ (by positivity)⟩
  nlinarith only [sq_nonneg (x*u/2)]

lemma Geometry.side_lower (h : Geometry u x) : 1/(2*u)^3 ≤ side u x := by
  have hu := h.positive
  have hg : 1/(2*u)^3 ≤ Clock.right u x := by
    rw [Clock.right, mul_pow, ← div_div]
    exact div_le_div_of_nonneg_right (by linarith only [h.skew.2]) (by positivity)
  apply hg.trans
  rw [side, Real.le_sqrt h.lengths.1.le (by
    exact mul_nonneg (h.lengths.1.trans_le h.lengths.2).le h.lengths.1.le), pow_two]
  exact mul_le_mul_of_nonneg_right h.lengths.2 h.lengths.1.le

private lemma cubert {v : ℝ} (hv : 0 < v) : (1/v^3)^(-(1/3:ℝ)) = v := by
  rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul hv.le]
  norm_num [Real.rpow_neg_one]

lemma Geometry.step_bounds (h : Geometry u x) : u ≤ step u x ∧ step u x ≤ 2*u := by
  refine ⟨(cubert h.positive).symm.trans_le
    (Real.rpow_le_rpow_of_nonpos h.side_positive h.side_upper (by norm_num)),?_⟩
  have hu := h.positive
  exact (Real.rpow_le_rpow_of_nonpos (by positivity) h.side_lower
    (by norm_num : -(1/3:ℝ) ≤ 0)).trans_eq (cubert (by positivity))

lemma Geometry.side_bound (h : Geometry u x) (hd : Large d) (hu : longStep d ≤ u) :
    side u x ≤ length d := by
  have hd₀ := hd.positive
  have ht := hd.shift_range.1
  calc
    _ ≤ 1/(longStep d)^3 := h.side_upper.trans (by gcongr)
    _ = _ := by
      rw [longStep, length, ← Real.rpow_mul_natCast hd₀.le, one_div,
        ← Real.rpow_neg hd₀.le]
      norm_num

end Kpz.Profile.UniformColour.Certificate.Square
