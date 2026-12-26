import Mathlib

/-!
# The scales of the registers

The base of the scales is a small power of the length `r`. Bounds by powers of the base become bounds by powers of `r`, and the radius of the locality is a logarithm.
-/

noncomputable section
open Filter
namespace Kpz.ThermalCorrected

/-- The base `b` of the scales for the length `r`. -/
structure Scales (A b r : ℕ) : Prop where
  two : 2 ≤ b
  upper : (r:ℝ) ≤ (b:ℝ)^(3*A^2)
  lower : (b:ℝ)^(3*A^2) ≤ 2^(3*A^2)*r

/-- Every large length has a base with any property of large numbers. -/
theorem exists_scales {A : ℕ} (hA : 1 ≤ A) {p : ℕ → Prop} (hp : ∀ᶠ b in atTop, p b) : ∀ᶠ r : ℕ in atTop, ∃ b, Scales A b r ∧ p b := by
  let G := 3*A^2
  have hG : 0 < G := by positivity
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  let f (r : ℕ) := ⌈(r:ℝ)^(1/(G:ℝ))⌉₊
  have hf : Tendsto f atTop atTop := tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hf.eventually (hp.and (eventually_ge_atTop 2)),eventually_ge_atTop 1] with r ⟨h₁,h₂⟩ hr
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h₀ : (1:ℝ) ≤ (r:ℝ)^(1/(G:ℝ)) := Real.one_le_rpow hr' (by positivity)
  have h₃ : ((r:ℝ)^(1/(G:ℝ)))^G = r := by rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith),one_div,inv_mul_cancel₀ hG'.ne',Real.rpow_one]
  refine ⟨f r,⟨h₂,?_,?_⟩,h₁⟩
  · calc (r:ℝ) = ((r:ℝ)^(1/(G:ℝ)))^G := h₃.symm
      _ ≤ _ := pow_le_pow_left₀ (by linarith) (Nat.le_ceil _) _
  · calc _ ≤ (2*(r:ℝ)^(1/(G:ℝ)))^G := pow_le_pow_left₀ (Nat.cast_nonneg _) (by have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ (r:ℝ)^(1/(G:ℝ)))).le; change (f r:ℝ) ≤ _ at this; linarith) _
      _ = _ := by rw [mul_pow,h₃]

namespace Scales
variable {A b r : ℕ} (h : Scales A b r)
include h

theorem one_le : (1:ℝ) ≤ b := by have := h.two; exact_mod_cast (by omega : 1 ≤ b)

theorem root (hA : 1 ≤ A) : (r:ℝ)^(1/3:ℝ) ≤ (b:ℝ)^(A^2) := by
  have hb := h.one_le
  calc _ ≤ ((b:ℝ)^(3*A^2))^(1/3:ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) h.upper (by norm_num)
    _ = _ := by
      rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith),← Real.rpow_natCast]
      congr 1
      push_cast
      ring

theorem pow_le (hA : 1 ≤ A) (x : ℕ) : (b:ℝ)^x ≤ 2^x*(r:ℝ)^((x:ℝ)/(3*A^2)) := by
  have hb := h.one_le
  have hG : (0:ℝ) < 3*(A:ℝ)^2 := by have : (1:ℝ) ≤ A := by exact_mod_cast hA
                                    positivity
  have h₁ : (b:ℝ) ≤ 2*(r:ℝ)^(1/(3*(A:ℝ)^2)) := by
    calc (b:ℝ) = ((b:ℝ)^(3*A^2))^(1/(3*(A:ℝ)^2)) := by
          rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith)]
          push_cast
          rw [mul_one_div_cancel hG.ne',Real.rpow_one]
      _ ≤ (2^(3*A^2)*r)^(1/(3*(A:ℝ)^2)) := Real.rpow_le_rpow (by positivity) h.lower (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _),← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
        push_cast
        rw [mul_one_div_cancel hG.ne',Real.rpow_one]
  calc _ ≤ (2*(r:ℝ)^(1/(3*(A:ℝ)^2)))^x := pow_le_pow_left₀ (by linarith) h₁ x
    _ = _ := by
      rw [mul_pow,← Real.rpow_natCast ((r:ℝ)^_),← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 2
      ring

end Scales

/-- A constant is smaller than one more power of the base. -/
theorem power_small (K : ℝ) {x y z : ℕ} (h : x+z < y) : ∀ᶠ b : ℕ in atTop, K*(b:ℝ)^x/(b:ℝ)^y ≤ 1/(b:ℝ)^z := by
  filter_upwards [eventually_ge_atTop (max 1 ⌈K⌉₊)] with b hb
  have h₁ : (1:ℝ) ≤ b := by exact_mod_cast (le_max_left _ _).trans hb
  have h₂ : K ≤ b := (Nat.le_ceil K).trans (by exact_mod_cast (le_max_right _ _).trans hb)
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_assoc,← pow_add]
  calc _ ≤ (b:ℝ)*(b:ℝ)^(x+z) := by gcongr
    _ = (b:ℝ)^(x+z+1) := by ring
    _ ≤ _ := pow_le_pow_right₀ h₁ h

/-- The radius of the locality. Its exponentials are bounded by single powers of the base. -/
theorem exists_radius {q : ℝ} (hq : 2 ≤ q) (T : ℕ) : ∀ᶠ b : ℕ in atTop, ∃ u : ℕ, u ≤ b ∧ (1/q)^u ≤ 1/(b:ℝ)^T ∧ ∀ l : ℝ, 1 ≤ l → l^T ≤ q → l^u ≤ l*b := by
  have hq₀ : 0 < Real.log q := Real.log_pos (by linarith)
  have hl : ∀ᶠ b : ℕ in atTop, (T/Real.log q)*Real.log b+1 ≤ b := by
    have h₁ : Tendsto (fun x : ℝ => (1/x)*((T/Real.log q)*Real.log x+1)) atTop (nhds 0) := by
      have h₂ := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul (T/Real.log q)
      have h₃ := h₂.add tendsto_inv_atTop_zero
      rw [mul_zero,add_zero] at h₃
      refine h₃.congr fun x => ?_
      simp only [id]
      ring
    filter_upwards [(h₁.comp tendsto_natCast_atTop_atTop).eventually_le_const zero_lt_one,eventually_ge_atTop 1] with b hb hb₁
    have hb' : (0:ℝ) < b := by exact_mod_cast hb₁
    simp only [Function.comp_apply] at hb
    rwa [one_div,inv_mul_le_iff₀ hb',mul_one] at hb
  filter_upwards [hl,eventually_ge_atTop 1] with b hb hb₁
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb₁
  have hb₀ : 0 ≤ Real.log b := Real.log_nonneg hb'
  let x := (T/Real.log q)*Real.log b
  have hx : 0 ≤ x := by positivity
  have hx' : Real.log q*x = T*Real.log b := by simp only [x]; field_simp
  refine ⟨⌈x⌉₊,?_,?_,fun l hl hlq => ?_⟩
  · exact_mod_cast (Nat.ceil_lt_add_one hx).le.trans hb
  · rw [one_div,inv_pow,one_div]
    refine inv_anti₀ (by positivity) ?_
    calc (b:ℝ)^T = Real.exp (Real.log q*x) := by rw [hx',← Real.log_pow,Real.exp_log (by positivity)]
      _ ≤ Real.exp (Real.log q*⌈x⌉₊) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.le_ceil x) hq₀.le)
      _ = _ := by rw [mul_comm,← Real.log_pow,Real.exp_log (by positivity)]
  · have hl₀ : 0 < l := by linarith
    have h₁ : T*Real.log l ≤ Real.log q := by rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hlq
    have h₂ := Real.log_nonneg hl
    calc l^⌈x⌉₊ = Real.exp (⌈x⌉₊*Real.log l) := by rw [← Real.log_pow,Real.exp_log (by positivity)]
      _ ≤ Real.exp (Real.log l+Real.log b) := by
        refine Real.exp_le_exp.mpr ?_
        have h₃ := (Nat.ceil_lt_add_one hx).le
        have h₄ : x*Real.log l ≤ Real.log b := by
          simp only [x]
          rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hq₀]
          nlinarith
        nlinarith
      _ = _ := by rw [Real.exp_add,Real.exp_log hl₀,Real.exp_log (by linarith)]

end Kpz.ThermalCorrected
