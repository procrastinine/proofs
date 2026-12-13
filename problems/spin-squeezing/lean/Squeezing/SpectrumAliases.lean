module

public import Squeezing.SpectrumSystem
public import Squeezing.ChordAngles
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Algebra.Order.Round

@[expose] public section

/-!
# Separating phase windings with two fixed observation times
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

open Real ChargeWave
namespace Echo


def chord (x : ℝ) := ‖phase (2*π*x)-1‖

theorem chord_nonneg (x : ℝ) : 0 ≤ chord x := norm_nonneg _

theorem rounded (x : ℝ) : 4*|x-round x| ≤ chord x := by
  have hp := Real.pi_pos
  have ha : |x*π-(round x:ℝ)*π| = |x-round x| *π := by
    rw [←sub_mul,abs_mul,abs_of_pos hp]
  have hb : |x*π-(round x:ℝ)*π| ≤ π/2 := by
    rw [ha]
    linarith only [mul_le_mul_of_nonneg_right (abs_sub_round x) hp.le]
  have hs := Real.mul_le_sin (abs_nonneg _) hb
  rw [←Real.abs_sin_eq_sin_abs_of_abs_le_pi (hb.trans (by linarith)),
    Real.sin_sub_int_mul_pi,abs_mul,abs_neg_one_zpow,one_mul,ha,
    show 2/π*(|x-round x| *π)=2*|x-round x| by field_simp] at hs
  rw [chord,phase,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    show 2*π*x/2=x*π by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

theorem diophantine {n : ℤ} (k : ℤ) (hn : n ≠ 0) :
    1 ≤ |√2*(n:ℝ)-(k:ℝ)| * |√2*(n:ℝ)+(k:ℝ)| := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have h₁ : √2*(n:ℝ) ≠ k := fun h =>
    irrational_sqrt_two.ne_rational k n ((eq_div_iff hn').mpr h)
  have h₂ : √2*(n:ℝ) ≠ -(k:ℝ) := by
    intro h
    apply irrational_sqrt_two.ne_rational (-k) n
    rw [eq_div_iff hn',Int.cast_neg,h]
  have he : (√2*(n:ℝ)-(k:ℝ))*(√2*(n:ℝ)+(k:ℝ)) =
      ((2*n^2-k^2:ℤ):ℝ) := by
    rw [mul_comm,←sq_sub_sq,mul_pow,Real.sq_sqrt (by norm_num)]
    push_cast
    rfl
  have h : (2*n^2-k^2:ℤ) ≠ 0 := by
    intro h
    rw [h,Int.cast_zero] at he
    exact (mul_ne_zero (sub_ne_zero.mpr h₁)
      (by intro h'; exact h₂ (eq_neg_of_add_eq_zero_left h'))) he
  rw [←abs_mul,he]
  exact_mod_cast (show 1 ≤ |(2*n^2-k^2:ℤ)| from Int.one_le_abs h)

theorem abs_nearest (x : ℝ) : |(round x:ℝ)| ≤ |x|+1/2 := by
  linarith only [abs_sub_round x,abs_sub_abs_le_abs_sub (round x:ℝ) x,
    abs_sub_comm x (round x:ℝ)]

theorem separated (x : ℝ) :
    loss x ≤ 4*(1+|x|)*(chord x+chord (√2*x)) := by
  have hn := rounded x
  have hk := rounded (√2*x)
  have hr := Real.sqrt_nonneg 2
  have hr' : √2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hc := chord_nonneg (√2*x)
  have hd := chord_nonneg x
  have hl : loss x ≤ 1 := min_le_left ..
  by_cases h : round x = 0
  · rw [h,Int.cast_zero,sub_zero] at hn
    have hs : |x| ≤ 1/2 := by simpa [h] using abs_sub_round x
    have hv : loss x ≤ x^2 := min_le_right ..
    have hw : x^2 ≤ |x| := by nlinarith [sq_abs x,abs_nonneg x]
    nlinarith only [hv,hw,hn,hc,hd,mul_nonneg (abs_nonneg x) (add_nonneg hd hc)]
  let n : ℝ := round x
  let k : ℝ := round (√2*x)
  have ha : |√2*n-k| ≤ chord x + chord (√2*x) := by
    rw [show √2*n-k = (√2*x-k)-√2*(x-n) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hr]
    have h₁ : √2*|x-n| ≤ 2*|x-n| := mul_le_mul_of_nonneg_right hr' (abs_nonneg _)
    change 4*|x-n| ≤ _ at hn
    change 4*|√2*x-k| ≤ _ at hk
    linarith only [h₁,hn,hk,hc,hd]
  have hb : |√2*n+k| ≤ 4*(1+|x|) := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg hr]
    have h₁ : |n| ≤ |x| + 1/2 := abs_nearest _
    have h₂ : |k| ≤ |√2*x|+1/2 := abs_nearest _
    rw [abs_mul,abs_of_nonneg hr] at h₂
    nlinarith [abs_nonneg x,abs_nonneg n]
  rw [mul_comm (4*(1+|x|))]
  exact hl.trans ((diophantine _ h).trans (mul_le_mul ha hb (abs_nonneg _) (add_nonneg hd hc)))

end Echo

end Squeezing.RotationSpectrum
