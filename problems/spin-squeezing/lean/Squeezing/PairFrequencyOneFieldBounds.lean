module

public import Squeezing.PairFrequencyOneField

@[expose] public section

/-!
# Uniform derivative bounds at small and large frequency

The explicit second derivative contains division by the seventh
power of the frequency. Its numerator vanishes to the same order.
To quantify the cancellation it suffices to integrate the elementary
bound on sin v − v three times.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency.One

private theorem power_step (f g : ℝ → ℝ) (k : ℕ) (hf : f 0 = 0)
    (hd : ∀ v, HasDerivAt f (g v) v) (hg : ∀ v, 0 < v → |g v| ≤ v^k)
    (v : ℝ) (hv : 0 < v) : |f v| ≤ v^(k+1) := by
  obtain ⟨s,hs,he⟩ := from_zero f g hf hd hv
  rw [he,abs_mul,abs_of_pos hv,pow_succ']
  exact mul_le_mul_of_nonneg_left ((hg s hs.1).trans
    (pow_le_pow_left₀ hs.1.le hs.2.le k)) hv.le

theorem sine_cubic (v : ℝ) (hv : 0 < v) : |Real.sin v-v| ≤ v^3 := by
  rw [abs_sub_comm]
  apply power_step (fun x => x-Real.sin x) (fun x => 1-Real.cos x) 2 (by simp)
    (fun x => (hasDerivAt_id' x).sub (Real.hasDerivAt_sin x)) _ v hv
  intro x _
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
  nlinarith [Real.one_sub_sq_div_two_le_cos (x:=x)]

theorem numerator₂_error (v : ℝ) (hv : 0 < v) : |numerator₂ v-v^3/3| ≤ v^5 := by
  apply power_step (fun x => numerator₂ x-x^3/3) (fun x => x*(Real.sin x-x)) 4
    (by simp [numerator₂]) _ _ v hv
  · intro x
    convert (numerator₂_deriv x).sub (((hasDerivAt_id' x).pow 3).div_const 3) using 1
    norm_num
    ring
  intro x hx
  rw [abs_mul,abs_of_pos hx,show x^4 = x*x^3 by ring]
  exact mul_le_mul_of_nonneg_left (sine_cubic x hx) hx.le

theorem numerator₁_error (v : ℝ) (hv : 0 < v) : |numerator₁ v-v^4/12| ≤ v^6 := by
  apply power_step (fun x => numerator₁ x-x^4/12) (fun x => numerator₂ x-x^3/3) 5
    (by simp [numerator₁]) _ numerator₂_error v hv
  intro x
  convert (numerator₁_deriv x).sub (((hasDerivAt_id' x).pow 4).div_const 12) using 1
  norm_num
  ring

theorem numerator_error (v : ℝ) (hv : 0 < v) : |numerator v-v^5/60| ≤ v^7 := by
  apply power_step (fun x => numerator x-x^5/60) (fun x => numerator₁ x-x^4/12) 6
    (by simp [numerator]) _ numerator₁_error v hv
  intro x
  convert (numerator_deriv x).sub (((hasDerivAt_id' x).pow 5).div_const 60) using 1
  norm_num
  ring

theorem numerator_bound (v : ℝ) (hv : 0 < v) : |numerator v| ≤ 6*v := by
  rw [abs_of_pos (numerator_pos hv),numerator]
  have hs := Real.abs_sin_le_abs (x:=v)
  rw [abs_of_pos hv] at hs
  nlinarith [Real.cos_le_one v,(abs_le.mp hs).1]

theorem numerator₁_bound (v : ℝ) (hv : 0 < v) : |numerator₁ v| ≤ 4+v := by
  unfold numerator₁
  rw [abs_le]
  constructor <;> nlinarith [Real.cos_le_one v,Real.neg_one_le_cos v,Real.sin_le_one v,
    Real.neg_one_le_sin v]

variable {x v : ℝ}

theorem F_bound (hx : 0 < x) : |F x| ≤ 1 := by
  have hv := Real.sqrt_pos.mpr hx
  have he := F_sq hv
  rw [Real.sq_sqrt hx.le] at he
  rw [he,abs_div,abs_of_pos (by positivity : 0 < Real.sqrt x^3),div_le_one (by positivity),
    abs_sub_comm]
  exact sine_cubic _ hv

theorem F_tail (hx : 0 < x) : |F x| ≤ 2/x := by
  rw [F,ite_eq_right hx.ne',abs_div,abs_of_pos hx,
    abs_of_nonneg (sub_nonneg.mpr (Real.sinc_le_one _))]
  exact div_le_div_of_nonneg_right
    (by linarith [(abs_le.mp (Real.abs_sinc_le_one (Real.sqrt x))).1]) hx.le

theorem F₁_error (hx : 0 < x) : |F₁ x + 1/120| ≤ x/2 := by
  have hv := Real.sqrt_pos.mpr hx
  rw [F₁,ite_eq_right hx.ne',show -numerator (Real.sqrt x)/(2*Real.sqrt x^5)+1/120 =
    -(numerator (Real.sqrt x)-Real.sqrt x^5/60)/(2*Real.sqrt x^5) by field_simp; ring,
    abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*Real.sqrt x^5)]
  apply (div_le_div_of_nonneg_right (numerator_error _ hv) (by positivity)).trans
  exact le_of_eq (by field_simp; rw [Real.sq_sqrt hx.le])

theorem F₁_tail (hx : 0 < x) : |F₁ x| ≤ 3/x^2 := by
  have hv := Real.sqrt_pos.mpr hx
  rw [F₁,ite_eq_right hx.ne',abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*Real.sqrt x^5)]
  apply (div_le_div_of_nonneg_right (numerator_bound _ hv) (by positivity)).trans
  exact le_of_eq (by field_simp; rw [show Real.sqrt x ^ 4 = x^2 by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hx.le]]; ring)

theorem F₁_bound (hx : 0 < x) : |F₁ x| ≤ 3 := by
  rcases le_total x 1 with h|h
  · exact (abs_le.mpr (by constructor <;> linarith [(abs_le.mp (F₁_error hx)).1,
      (abs_le.mp (F₁_error hx)).2]))
  exact (F₁_tail hx).trans (div_le_self (by norm_num) (one_le_pow₀ h))

theorem F₂_bound (hx : 0 < x) : |F₂ x| ≤ 2 := by
  have hv := Real.sqrt_pos.mpr hx
  have hh (v : ℝ) (hv : 0 < v) : |5*numerator v - v*numerator₁ v| ≤ 6*v^7 := by
    rw [show 5*numerator v - v*numerator₁ v =
      5*(numerator v-v^5/60)-v*(numerator₁ v-v^4/12) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos hv,abs_of_pos (by norm_num : (0:ℝ)<5)]
    apply (add_le_add (mul_le_mul_of_nonneg_left (numerator_error v hv) (by norm_num))
      (mul_le_mul_of_nonneg_left (numerator₁_error v hv) hv.le)).trans
    exact le_of_eq (by ring)
  rw [F₂,ite_eq_right hx.ne',abs_div,abs_of_pos (by positivity : 0 < 4*Real.sqrt x^7),
    div_le_iff₀ (by positivity)]
  exact (hh _ hv).trans (by linarith [show 0 < Real.sqrt x^7 by positivity])

theorem F₂_large (hx : 1 ≤ x) : |F₂ x| ≤ 10/Real.sqrt x^5 := by
  have hv := (Real.one_le_sqrt).mpr hx
  have hp := zero_lt_one.trans_le hv
  rw [F₂,ite_eq_right (zero_lt_one.trans_le hx).ne',abs_div,
    abs_of_pos (by positivity : 0 < 4*Real.sqrt x^7)]
  apply (div_le_div_of_nonneg_right (abs_sub _ _) (by positivity)).trans
  rw [abs_mul,abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ)<5)]
  apply (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (numerator_bound _ hp) (by norm_num))
      (mul_le_mul_of_nonneg_left (numerator₁_bound _ hp) hp.le)) (by positivity)).trans
  field_simp
  nlinarith

theorem F₂_tail (hx : 0 < x) : |F₂ x| ≤ 10/x^2 := by
  rcases le_total x 1 with h|h
  · apply (F₂_bound hx).trans
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  apply (F₂_large h).trans
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
    have hv := (Real.one_le_sqrt).mpr h
    have ht := pow_le_pow_right₀ hv (by decide : 4 ≤ 5)
    rwa [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hx.le] at ht)

end Squeezing.PairNoise.Frequency.One
