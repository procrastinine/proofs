module

public import Kpz.Profile.WaveUniformPrices

/-!
# Error bounds for the three centred measurements

For a step d^(-r), expand the three phase errors in powers of d and
log d. The first two occur as products in the height comparison, so
we divide them by the square root of the common scale factor. The
bounds below use the same exponential estimate as the comparison
at the longer step.
-/

@[expose] public section

noncomputable section

open Real

namespace Kpz.Profile.Adjacent.Spin

open UniformColour.Certificate

variable {d r : ℝ}

def zeta (d : ℝ) := 100000 * d^(-(1/40:ℝ))

lemma zeta_eq (hd : 0 < d) :
    zeta d = (d / 10^200)^(-(1/40:ℝ)) := by
  rw [Real.div_rpow hd.le (by positivity),← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 10),
    show ((200:ℕ):ℝ)*(-(1/40:ℝ)) = -((5:ℕ):ℝ) by norm_num,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 10),Real.rpow_natCast,zeta]
  ring

lemma scale_bounds (hd : Threshold 200 d) : 0 < zeta d ∧ zeta d ≤ 1 := by
  have hp := hd.positive
  refine ⟨by unfold zeta; positivity,?_⟩
  rw [zeta, Real.rpow_neg hp.le,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  rw [show (100000:ℝ) = 10^5 by norm_num]
  exact hd.power 5 (a := 1/40) (by norm_num) (by norm_num)

def phase₁ (d r : ℝ) : ℝ :=
  (1.275/2.2 * 1.8*r * log d + (1.275/2.2 * (log 218+12) + 0.33*2.2^4)) *
    d^(-(r*(2/5)))

def phase₂ (d r : ℝ) : ℝ :=
  (1.275/1.55 * (15/7)*r * log d + (1.275/1.55 * (log 241+12) + 0.42*1.55^6)) *
    d^(-(r*(4/7)))

def phase₃ (d r : ℝ) : ℝ :=
  (1.275/1.5 * (23/6)*r * log d + (1.275/1.5 * (log 113+12) + 0.42*1.5^8)) *
    d^(-(r*(2/3))) + (12*r*log d + 12) * d^(-r)

private lemma log_bound {x u : ℝ} (hx : 0 < x) (hu : 0 ≤ u)
    (he : x/100 ≤ expMinorant u) : log x ≤ 4.606+u := by
  have h := Real.log_le_log (by positivity : 0 < x/100) (he.trans (expMinorant_le hu))
  rw [Real.log_exp,Real.log_div hx.ne' (by norm_num),
    show (100:ℝ) = 10^2 by norm_num,Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,log_ten_upper]

private lemma sqrt_bound (hd : Threshold 200 d) {a b B p C : ℝ} (hc : 0 ≤ C) (hb : b ≤ B)
    (h : (a*log d + B)*d^(-p) ≤ (C*316)*d^(-(1/80:ℝ))) :
    (a*log d + b)*d^(-p) ≤ C*√(zeta d) := by
  have hp := hd.positive
  refine (mul_le_mul_of_nonneg_right (add_le_add_right hb _) (by positivity)).trans (h.trans ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,← Real.rpow_mul_natCast hp.le,zeta,
    show (-(1/80:ℝ))*((2:ℕ):ℝ) = -(1/40) by norm_num]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

private lemma full_bound (hd : Threshold 200 d) {a b B p C : ℝ} (hb : b ≤ B)
    (h : (a*log d + B)*d^(-p) ≤ (C*100000)*d^(-(1/40:ℝ))) :
    (a*log d + b)*d^(-p) ≤ C*zeta d := by
  have hp := hd.positive
  rw [zeta, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (add_le_add_right hb _) (by positivity)).trans h

private lemma log₁ : log 218 ≤ 5.39 := by
  exact (log_bound (x := 218) (u := 0.784) (by norm_num) (by norm_num)
    (by norm_num [expMinorant])).trans (by norm_num)

private lemma log₂ : log 241 ≤ 5.49 := by
  exact (log_bound (x := 241) (u := 0.884) (by norm_num) (by norm_num)
    (by norm_num [expMinorant])).trans (by norm_num)

private lemma log₃ : log 113 ≤ 4.73 := by
  exact (log_bound (x := 113) (u := 0.124) (by norm_num) (by norm_num)
    (by norm_num [expMinorant])).trans (by norm_num)

structure PhaseBounds (d r f s t : ℝ) : Prop where
  first : phase₁ d r ≤ f*√(zeta d)
  second : phase₂ d r ≤ s*√(zeta d)
  third : phase₃ d r ≤ t*zeta d

set_option maxHeartbeats 1000000 in
theorem narrow (hd : Threshold 200 d) :
    PhaseBounds d (3/64) 0.00720 0.00026 0.000054 := by
  constructor
  · unfold phase₁
    refine sqrt_bound hd (by norm_num) (B := 1.275/2.2 * (5.39+12) + 0.33*2.2^4)
      (by linarith only [log₁]) ?_
    apply Price.linear_price hd 1 <;> norm_num [expMinorant]
  · unfold phase₂
    refine sqrt_bound hd (by norm_num) (B := 1.275/1.55 * (5.49+12) + 0.42*1.55^6)
      (by linarith only [log₂]) ?_
    apply Price.linear_price hd 2 <;> norm_num [expMinorant]
  · rw [phase₃, show (0.000054:ℝ) = 0.0000538 + 0.0000002 by norm_num,add_mul _ _ (zeta d)]
    refine add_le_add ?_ ?_
    · refine full_bound hd (B := 1.275/1.5 * (4.73+12) + 0.42*1.5^8)
        (by linarith only [log₃]) ?_
      apply Price.linear_price hd 1 <;> norm_num [expMinorant]
    · refine full_bound hd le_rfl ?_
      apply Price.linear_price hd 4 <;> norm_num [expMinorant]

set_option maxHeartbeats 1000000 in
theorem wide (hd : Threshold 200 d) :
    PhaseBounds d (7/160) 0.01230 0.00056 0.000134 := by
  constructor
  · unfold phase₁
    refine sqrt_bound hd (by norm_num) (B := 1.275/2.2 * (5.39+12) + 0.33*2.2^4)
      (by linarith only [log₁]) ?_
    apply Price.linear_price hd 1 <;> norm_num [expMinorant]
  · unfold phase₂
    refine sqrt_bound hd (by norm_num) (B := 1.275/1.55 * (5.49+12) + 0.42*1.55^6)
      (by linarith only [log₂]) ?_
    apply Price.linear_price hd 2 <;> norm_num [expMinorant]
  · rw [phase₃, show (0.000134:ℝ) = 0.00013354 + 0.00000046 by norm_num,add_mul _ _ (zeta d)]
    refine add_le_add ?_ ?_
    · refine full_bound hd (B := 1.275/1.5 * (4.73+12) + 0.42*1.5^8)
        (by linarith only [log₃]) ?_
      apply Price.linear_price hd 0 <;> norm_num [expMinorant]
    · refine full_bound hd le_rfl ?_
      apply Price.linear_price hd 3 <;> norm_num [expMinorant]

end Kpz.Profile.Adjacent.Spin
