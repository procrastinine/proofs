module

public import Squeezing.SpectrumEcho
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Detecting slow spatial modes with two observation times

The measure of a mode is its squared overlap with the nonuniform
part of the static tilt. Its frequency is the positive square root
of an eigenvalue of the linearized evolution.
-/

noncomputable section
namespace Squeezing.SpinWave
open Filter Real RotationSpectrum
open scoped Topology

def resolvent (x : ℝ) : ℝ := 1/(1+x^2)

theorem sin_eq (x : ℝ) : sin x = x * sinc x := by
  by_cases h : x = 0
  · simp [h]
  rw [sinc_of_ne_zero h,mul_div_cancel₀ _ h]

theorem chord_eq (x : ℝ) : Echo.chord (x/π) = 2 * (|x| * |sinc x|) := by
  have hp := pi_pos
  rw [Echo.chord,ChargeWave.phase,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    show 2*π*(x/π)/2=x by field_simp, sin_eq,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem upper (x : ℝ) : sinc x ^ 2 ≤ 2 * resolvent x := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_one x) 2
  rw [sq_abs,sin_eq,mul_pow,one_pow] at h
  rw [resolvent,←mul_div_assoc, le_div_iff₀ (by positivity)]
  linarith only [Law.sinc_cap x,h]

theorem large (x : ℝ) (hx : 1/2 ≤ |x|) :
    resolvent x ≤ 4096 * (|sinc x| + |sinc (√2*x)|) := by
  have hp := pi_pos
  have h1 : 1/8 ≤ |x/π| := by
    rw [abs_div,abs_of_pos hp,le_div_iff₀ hp]
    linarith only [hx,pi_lt_four]
  have h2 : 1/64 ≤ loss (x/π) := by
    apply le_min (by norm_num)
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8) h1 2
    rw [sq_abs] at this
    linarith only [this]
  have h3 := h2.trans (Echo.separated (x/π))
  rw [← mul_div_assoc,chord_eq,chord_eq,abs_mul (√2),abs_of_nonneg (sqrt_nonneg _)] at h3
  have h4 : |x/π| ≤ |x| := by
    rw [abs_div,abs_of_pos hp]
    exact div_le_self (abs_nonneg _) (by linarith [two_le_pi])
  have h5 : √2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h6 : 1/64 ≤ 4*(1+|x|)*(2*(|x| * |sinc x|)+2*(2*|x| * |sinc (√2*x)|)) := by
    apply h3.trans
    gcongr
  have h7 : (1+|x|)*|x| ≤ 2*(1+x^2) := by
    nlinarith [sq_abs x,sq_nonneg (|x|-1)]
  rw [resolvent,div_le_iff₀ (by positivity)]
  have h8 := mul_le_mul_of_nonneg_right h7 (add_nonneg (abs_nonneg (sinc x))
    (abs_nonneg (sinc (√2*x))))
  have h9 : 0 ≤ (1+|x|)*|x| * |sinc x| := by positivity
  have h10 : 0 ≤ (1+x^2)*(|sinc x| + |sinc (√2*x)|) := by positivity
  linear_combination 64*h6 + 1024*h8 + 512*h9 + 2048*h10

theorem two_times (x : ℝ) :
    (resolvent x)^2 ≤ 33554432 * (sinc x ^ 2 + sinc (√2*x) ^ 2) := by
  have h0 : 0 ≤ resolvent x := by unfold resolvent; positivity
  rcases le_total (1/2) |x| with hx|hx
  · apply (pow_le_pow_left₀ h0 (large x hx) 2).trans
    have h := sq_nonneg (|sinc x|-|sinc (√2*x)|)
    rw [sub_sq,sq_abs,sq_abs] at h
    rw [mul_pow,add_sq,sq_abs,sq_abs]
    linarith
  have h1 : resolvent x ≤ 1 := by
    rw [resolvent,div_le_iff₀ (by positivity)]
    nlinarith
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at h2
  nlinarith only [pow_le_pow_left₀ h0 h1 2, Law.sinc_floor x,h2,sq_nonneg (sinc (√2*x))]

end Squeezing.SpinWave
