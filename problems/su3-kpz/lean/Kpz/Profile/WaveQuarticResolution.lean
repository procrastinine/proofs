module

public import Kpz.Profile.WaveQuarticWindows
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Comparison with the limiting quotient

At momenta of size at least half the resolution, the logarithmic
factor in the comparison costs an arbitrarily small power. In this
range two successive comparisons control their difference directly.
-/

@[expose] public section

noncomputable section

open Real Filter Asymptotics
open scoped Topology

namespace Kpz.Profile.Quartic

variable {A : ℕ → ℝ → ℝ} {J : ℝ → ℝ} {b C m K : ℝ}

/-- The difference at radius `2^(-(n+1))` from the preceding measurement. -/
def increment (A : ℕ → ℝ → ℝ) (n : ℕ) (x : ℝ) := A (n+1) x - A n x

lemma resolution_pos (n : ℕ) : 0 < (1/2:ℝ)^n := by positivity

lemma resolution_le (n : ℕ) : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

lemma resolution_limit : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma summable_scales (hb : 0 < b) : Summable (fun n : ℕ => ((1/2:ℝ)^n)^b) := by
  have h := summable_geometric_of_lt_one
    (show 0 ≤ (1/2:ℝ)^b by positivity) (Real.rpow_lt_one (by norm_num) (by norm_num) hb)
  apply h.congr
  intro n
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/2),mul_comm,Real.rpow_natCast_mul
    (by norm_num : (0:ℝ) ≤ 1/2)]

lemma summable_succ_scales (hb : 0 < b) : Summable (fun n : ℕ => ((1/2:ℝ)^(n+1))^b) :=
  (summable_nat_add_iff 1).mpr (summable_scales hb)

/-- The comparison is only used for `r/2 ≤ |k| ≤ 1`. -/
theorem absorb_log (hC : 0 ≤ C) (hb : b < 1)
    (h : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, (1/2:ℝ)^n/2 ≤ |x| → |x| ≤ 1 →
      |A n x - J x| ≤ C * (1/2:ℝ)^n * (log (2/(|x| * ((1/2:ℝ)^n)^2)))^m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, (1/2:ℝ)^n/2 ≤ |x| → |x| ≤ 1 →
      |A n x - J x| ≤ K * ((1/2:ℝ)^n)^b := by
  let s := (1-b)/3
  have hs : 0 < s := by unfold s; linarith
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop m hs).bound zero_lt_one)
  have hi : Tendsto (fun n : ℕ => ((1/2:ℝ)^n)⁻¹) atTop atTop := by
    simpa only [← inv_pow,one_div,inv_inv] using
      tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  refine ⟨C*4^s,by positivity,?_⟩
  filter_upwards [h,hi.eventually (eventually_ge_atTop M)] with n hn hn'
  intro x hx hy
  apply (hn x hx hy).trans
  let r := (1/2:ℝ)^n
  have hr : 0 < r := resolution_pos n
  have hr' : r ≤ 1 := resolution_le n
  change r/2 ≤ |x| at hx
  change M ≤ r⁻¹ at hn'
  have hx₀ : 0 < |x| := by linarith
  have ht : r⁻¹ ≤ 2/(|x| * r^2) := by
    rw [← one_div,div_le_div_iff₀ hr (by positivity),one_mul]
    exact (mul_le_of_le_one_left (sq_nonneg r) hy).trans (by nlinarith)
  have ht' : 2/(|x| * r^2) ≤ 4 * r^(-(3:ℝ)) := by
    rw [Real.rpow_neg hr.le,Real.rpow_ofNat,← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg r)]
  have hl := hM _ (hn'.trans ht)
  rw [Real.norm_eq_abs,one_mul,Real.norm_of_nonneg (by positivity)] at hl
  have hv := (le_abs_self _).trans (hl.trans (Real.rpow_le_rpow (by positivity) ht' hs.le))
  apply (mul_le_mul_of_nonneg_left hv (show 0 ≤ C*r by positivity)).trans_eq
  change C*r * (4*r^(-(3:ℝ)))^s = C*4^s * r^b
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by positivity),← Real.rpow_mul hr.le,
    show -(3:ℝ)*s = b-1 by unfold s; ring,Real.rpow_sub hr,Real.rpow_one]
  field_simp

lemma increment_far (hK : 0 ≤ K) (hb' : b ≤ 1)
    (h : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, (1/2:ℝ)^n/2 ≤ |x| → |x| ≤ 1 →
      |A n x - J x| ≤ K * ((1/2:ℝ)^n)^b) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, (1/2:ℝ)^(n+1) ≤ |x| → |x| ≤ 1 →
      |increment A n x| ≤ 3*K * ((1/2:ℝ)^(n+1))^b := by
  filter_upwards [h,(tendsto_add_atTop_nat 1).eventually h] with n hn hn'
  intro x hx hy
  have hr := resolution_pos (n+1)
  have ht : (1/2:ℝ)^n = 2 * (1/2:ℝ)^(n+1) := by simp only [pow_succ]; ring
  have h₁ := hn x (by rw [ht]; linarith) hy
  have h₂ := hn' x (by linarith) hy
  have hd : (2:ℝ)^b ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hb'
  rw [ht,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le] at h₁
  have hh := abs_sub_le (A (n+1) x) (J x) (A n x)
  rw [abs_sub_comm (J x) (A n x)] at hh
  unfold increment
  linarith only [h₁,h₂,hh,mul_le_mul_of_nonneg_right hd (show 0 ≤ K*((1/2:ℝ)^(n+1))^b by positivity)]

lemma measurement_limit (hb : 0 < b)
    (h : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, (1/2:ℝ)^n/2 ≤ |x| → |x| ≤ 1 →
      |A n x - J x| ≤ K * ((1/2:ℝ)^n)^b)
    {x : ℝ} (hx : x ≠ 0) (hy : |x| ≤ 1) :
    Tendsto (fun n => A n x) atTop (𝓝 (J x)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht := ((summable_scales hb).tendsto_atTop_zero.const_mul K)
  rw [mul_zero] at ht
  refine squeeze_zero' (.of_forall fun n => dist_nonneg) ?_ ht
  filter_upwards [h,resolution_limit.eventually (gt_mem_nhds (abs_pos.mpr hx))]
    with n hn hr
  rw [Real.dist_eq]
  exact hn x (by linarith [resolution_pos n]) hy

end Kpz.Profile.Quartic
