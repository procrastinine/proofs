module

public import Squeezing.PairVariance

@[expose] public section

/-!
# A lower bound for every physical squeezing direction
-/

noncomputable section
namespace Squeezing.PairNoise
open Filter
open scoped Topology

open ChainOperators Conjecture Mixed MixedNoise OAT
open scoped InnerProductSpace
open CubicTime

theorem shear_bound (n : ℕ) (s : ℝ) :
    |Mixed.shear n 1 (s/particles n)| ≤ |s| := by
  have hn := size_pos n
  rw [Mixed.shear,mul_one,abs_mul,abs_mul,abs_pow,abs_of_pos (by positivity : 0<(n:ℝ)+1)]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity))
    (pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)) (by positivity) (by positivity)) ?_
  rw [mul_one,abs_div,abs_of_pos hn]
  calc
    _ ≤ particles n * (|s|/particles n) := by
      gcongr
      unfold particles
      linarith
    _ = _ := mul_div_cancel₀ _ hn.ne'

theorem cross_square {n : ℕ} {ρ : Op (n+2)} {s D e : ℝ}
    (h : Comparison ρ s D e) : cross ρ^2 ≤ 2*(s^2+e^2) := by
  have ht := (abs_sub_abs_le_abs_sub _ _).trans h.shear
  have hu : |cross ρ| ≤ |s| + e := by linarith only [ht,shear_bound n s]
  have hh := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hh
  nlinarith only [hh,sq_abs s,sq_nonneg (|s| - e)]

theorem comparison_lower {n : ℕ} {ρ : Op (n+2)} {s D e : ℝ}
    (h : Comparison ρ s D e) (hp : magnetization ρ ≠ 0) (he : e^2 ≤ 1+D)
    (hv : 1/2 ≤ spinDet ρ/prediction n s D) :
    1 ≤ trialCost ρ * (6+4*(s^2/(1+D))) := by
  have hd := h.positive
  have ht := h.centered.trial_nonnegative
  rw [le_div_iff₀ (prediction_pos _ _ hd)] at hv
  have hb : magnetization ρ^2 * (1+cross ρ^2) ≤ 3*(1+D)+2*s^2 :=
    le_trans (mul_le_of_le_one_left (by positivity) h.centered.contrast) (by
      linarith only [cross_square h,he,hd])
  have hu := mul_le_mul_of_nonneg_left hb ht
  rw [Centered.trial_identity hp] at hu
  have hl : 1+D ≤ 2*trialCost ρ*(3*(1+D)+2*s^2) := by
    linarith only [hv,hu,prediction_lower n s D]
  field_simp
  linarith only [hl]

variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {s D e : ℕ → ℝ}

namespace Approx

variable (h : Approx ρ s D e)
include h

theorem lower : ∀ᶠ k in atTop, 1 ≤ trialCost (ρ k)*(6+4*(s k^2/(1+D k))) := by
  filter_upwards [h.finite,h.signal,h.error.eventually_lt_const zero_lt_one,
    h.variance.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num)] with k hk hp he hv
  have := hk.positive
  rw [div_lt_iff₀ (by positivity),one_mul] at he
  apply comparison_lower hk hp _ hv.le
  exact (pow_le_pow_left₀ hk.err_nonneg he.le 2).trans_eq (Real.sq_sqrt (by positivity))

theorem necessary (hρ : Vanishing ρ) :
    Tendsto (fun k => s k^2/(1+D k)) atTop atTop := by
  have ht := ((vanishing_iff h.centered).mp hρ).2
  refine tendsto_atTop.2 fun C => ?_
  have hs := ht.mul_const (6+4*C)
  rw [zero_mul] at hs
  filter_upwards [h.centered,h.lower,hs.eventually_lt_const zero_lt_one] with k hk hb hu
  by_contra! hlt
  exact hu.not_ge (hb.trans
    (mul_le_mul_of_nonneg_left (by linarith only [hlt]) hk.trial_nonnegative))

end Approx

end Squeezing.PairNoise
