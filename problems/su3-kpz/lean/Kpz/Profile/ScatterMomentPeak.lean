import Kpz.Profile.ScatterOpticalVariance

/-!
# Maximization of the rational function of squared rapidity

At the maximizer, two weighted arithmetic means have matching powers
in their geometric means. Their product gives the global inequality
without a local derivative argument.
-/

noncomputable section

open Real

namespace Kpz.Profile.Optical

/-- Four times the squared ratio between rapidity and width. -/
def peakSquare (c : ℝ) := (1 + √(1+15*c))/3

lemma peakSquare_pos (c : ℝ) : 0 < peakSquare c := by unfold peakSquare; positivity

lemma peakSquare_eq {c : ℝ} (hc : 0 < c) :
    let x := peakSquare c
    3*x^2 = 2*x+5*c := by
  dsimp only [peakSquare]
  linear_combination (sq_sqrt (show 0 ≤ 1+15*c by positivity))/3

private lemma peak_comparison {x y c : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (h : 3*x^2 = 2*x+5*c) :
    1 ≤ (x*(1+y)/(y*(1+x)))^5 * ((y+c)/(x+c))^3 := by
  let t := 1/(1+x)
  let v := x/(x+c)
  have he : t * ((5:ℕ):ℝ) = v * ((3:ℕ):ℝ) := by
    unfold t v
    push_cast
    field_simp
    linear_combination -h
  have ha : (x/y)^t ≤ x*(1+y)/(y*(1+x)) := by
    have h₁ := Real.geom_mean_le_arith_mean2_weighted
      (show 0 ≤ t by unfold t;positivity) (show 0 ≤ x/(1+x) by positivity)
      (show 0 ≤ x/y by positivity) (show (0:ℝ) ≤ 1 by norm_num)
      (by unfold t;rw [←add_div,div_self (by positivity)])
    rw [Real.one_rpow,mul_one] at h₁
    refine h₁.trans_eq ?_
    unfold t
    field_simp
  have hb : (y/x)^v ≤ (y+c)/(x+c) := by
    have h₂ := Real.geom_mean_le_arith_mean2_weighted
      (show 0 ≤ v by unfold v;positivity) (show 0 ≤ c/(x+c) by positivity)
      (show 0 ≤ y/x by positivity) (show (0:ℝ) ≤ 1 by norm_num)
      (by unfold v;rw [←add_div,div_self (by positivity)])
    rw [Real.one_rpow,mul_one] at h₂
    refine h₂.trans_eq ?_
    unfold v
    field_simp
  refine le_trans (le_of_eq ?_) (mul_le_mul
    (pow_le_pow_left₀ (by positivity) ha 5) (pow_le_pow_left₀ (by positivity) hb 3)
    (by positivity) (by positivity))
  rw [←Real.rpow_mul_natCast (by positivity),←Real.rpow_mul_natCast (by positivity),he,
    ← Real.mul_rpow (by positivity) (by positivity),div_mul_div_comm,mul_comm x y,
    div_self (by positivity),Real.one_rpow]

theorem peak_max {c y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) :
    let x := peakSquare c
    y^5/((1+y)^5*(y+c)^3) ≤ x^5/((1+x)^5*(x+c)^3) := by
  intro x
  have hx : 0 < x := peakSquare_pos _
  rcases hy.eq_or_lt with hy|hy
  · rw [←hy,zero_pow (by decide : (5:ℕ) ≠ 0),zero_div]
    positivity
  have hp := peak_comparison hc hx hy (peakSquare_eq hc)
  field_simp at hp ⊢
  exact hp

end Kpz.Profile.Optical
