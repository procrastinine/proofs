import Mathlib

/-!
# The choice of the lengths

All lengths in a block of `h` sites are powers of one large number `u` with `h = u^160`, up to constants.
-/

namespace Kpz.ThermalOrder
open Filter

/-- A higher power dominates. -/
theorem power_dominates (C : ℝ) {a b : ℕ} (h : a < b) : ∀ᶠ u : ℝ in atTop, C*u^a ≤ u^b := by
  filter_upwards [eventually_ge_atTop (max 1 C)] with u hu
  have h₁ : 1 ≤ u := (le_max_left _ _).trans hu
  have h₂ : C ≤ u := (le_max_right _ _).trans hu
  calc _ ≤ u*u^a := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = u^(a+1) := by ring
    _ ≤ _ := pow_le_pow_right₀ h₁ h

/-- An exponential of a higher power dominates. -/
theorem exponential_dominates (C c : ℝ) {d : ℝ} (hd : 0 < d) (a : ℕ) {p q : ℕ} (hpq : p < q) (hq : 2 ≤ q) : ∀ᶠ u : ℝ in atTop, C*u^a*Real.exp (c*u^p) ≤ Real.exp (d*u^q) := by
  filter_upwards [eventually_ge_atTop (max (max 1 C) ((1+a+|c|)/d))] with u hu
  have h₁ : 1 ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have h₂ : C ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have h₃ : 1+a+|c| ≤ d*u := by rw [← div_le_iff₀' hd]; exact (le_max_right _ _).trans hu
  have h₄ : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h₅ : u^a ≤ Real.exp (a*u) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) h₄ a
  have h₆ : u ≤ u^(q-1) := le_self_pow₀ h₁ (by omega)
  have h₇ : u^p ≤ u^(q-1) := pow_le_pow_right₀ h₁ (by omega)
  have h₈ : 0 ≤ u^(q-1) := by positivity
  calc _ ≤ Real.exp u*Real.exp (a*u)*Real.exp (|c| * u^p) := by
        refine mul_le_mul (mul_le_mul (h₂.trans h₄) h₅ (by positivity) (Real.exp_pos _).le) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
        exact mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
    _ = Real.exp (u+a*u+|c| * u^p) := by rw [Real.exp_add,Real.exp_add]
    _ ≤ _ := by
      refine Real.exp_le_exp.mpr ?_
      have a₁ : (a:ℝ)*u ≤ a*u^(q-1) := mul_le_mul_of_nonneg_left h₆ (Nat.cast_nonneg a)
      have a₂ : |c| * u^p ≤ |c| * u^(q-1) := mul_le_mul_of_nonneg_left h₇ (abs_nonneg c)
      calc _ ≤ (1+a+|c|)*u^(q-1) := by linarith
        _ ≤ d*u*u^(q-1) := mul_le_mul_of_nonneg_right h₃ h₈
        _ = d*u^(q-1+1) := by ring
        _ = _ := by rw [show q-1+1 = q by omega]

/-- The lengths in a block of `h` sites. The edges have width `w`, the sizes of the cutoff go up to `2^J₁*q₀`, and the grids have widths that are powers of `m`. -/
structure Lengths (u : ℝ) (m M k₁ k₂ h L a₀ P q₀ w J₁ : ℕ) : Prop where
  large : 1 ≤ u
  height : (h:ℝ) = u^160
  spacing : u^10 ≤ L ∧ (L:ℝ) ≤ 2*u^10
  grid : u^39 ≤ (m:ℝ)^a₀ ∧ (m:ℝ)^a₀ ≤ u^40
  steps : (m:ℝ)^P ≤ u^4 ∧ u^4 ≤ (m:ℝ)^(P+1)
  finer : 1 ≤ P ∧ P ≤ a₀
  finest : u^35 ≤ (m:ℝ)^(a₀-P)
  start : u^80 ≤ q₀ ∧ (q₀:ℝ) ≤ 2*u^80
  edge : k₁*w ≤ h ∧ h ≤ 2*k₁*w
  size : k₂*(2^J₁*q₀) ≤ h ∧ h ≤ 2*k₂*(2^J₁*q₀)
  levels : 6*M ≤ J₁ ∧ (J₁:ℝ)+1 ≤ 320*u

set_option maxRecDepth 4000 in
theorem lengths_exist {m : ℕ} (hm : 2 ≤ m) (M : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) : ∀ᶠ u : ℝ in atTop, ∀ h : ℕ, (h:ℝ) = u^160 → ∃ L a₀ P q₀ w J₁, Lengths u m M k₁ k₂ h L a₀ P q₀ w J₁ := by
  have hm₁ : (1:ℝ) < m := by exact_mod_cast hm
  have hm₀ : (0:ℝ) < m := by linarith
  filter_upwards [eventually_ge_atTop (max 2 (m:ℝ)),power_dominates (4*k₂*2^(6*M)) (show 0 < 80 by norm_num),power_dominates (2*k₁) (show 0 < 160 by norm_num),power_dominates (4*k₂) (show 80 < 160 by norm_num),power_dominates (m^2) (show 0 < 4 by norm_num)] with u hu₀ d₁ d₂ d₃ d₄ h hh
  have hu₂ : 2 ≤ u := (le_max_left _ _).trans hu₀
  have hu : 1 ≤ u := by linarith
  have hu₃ : 0 < u := by linarith
  have hum : m ≤ u := (le_max_right _ _).trans hu₀
  have hup (k : ℕ) : 1 ≤ u^k := one_le_pow₀ hu
  let L := ⌈u^10⌉₊
  let a₀ := Nat.log m ⌊u^40⌋₊
  let P := a₀/10
  let q₀ := ⌈u^80⌉₊
  let w := h/k₁
  let J₁ := Nat.log 2 (h/(k₂*q₀))
  have hL := Nat.ceil_lt_add_one (pow_nonneg hu₃.le 10)
  have hq := Nat.ceil_lt_add_one (pow_nonneg hu₃.le 80)
  have hq₁ : u^80 ≤ q₀ := Nat.le_ceil _
  have hq₂ : (q₀:ℝ) ≤ 2*u^80 := by linarith [hup 80]
  have hq₀ : 0 < q₀ := by
    have : (0:ℝ) < q₀ := by linarith [hup 80]
    exact_mod_cast this
  have hfloor : ⌊u^40⌋₊ ≠ 0 := (Nat.floor_pos.mpr (hup 40)).ne'
  have ha₁ : (m:ℝ)^a₀ ≤ u^40 := by
    have : ((m^a₀:ℕ):ℝ) ≤ ⌊u^40⌋₊ := by exact_mod_cast Nat.pow_log_le_self m hfloor
    push_cast at this
    exact this.trans (Nat.floor_le (by positivity))
  have ha₂ : u^40 < (m:ℝ)^(a₀+1) := by
    have := (Nat.floor_lt (by positivity)).mp (Nat.lt_pow_succ_log_self (b:=m) (by omega) ⌊u^40⌋₊)
    push_cast at this
    exact this
  have hP₁ : (m:ℝ)^P ≤ u^4 := by
    refine le_of_pow_le_pow_left₀ (n:=10) (by norm_num) (by positivity) ?_
    rw [← pow_mul,← pow_mul]
    exact (pow_le_pow_right₀ hm₁.le (by omega)).trans ha₁
  have hP₂ : u^4 ≤ (m:ℝ)^(P+1) := by
    refine le_of_pow_le_pow_left₀ (n:=10) (by norm_num) (by positivity) ?_
    rw [← pow_mul,← pow_mul]
    exact ha₂.le.trans (pow_le_pow_right₀ hm₁.le (by omega))
  have hP₃ : 1 ≤ P := by
    by_contra hc
    have hP₀ : P = 0 := by omega
    rw [hP₀,zero_add,pow_one] at hP₂
    rw [pow_zero,mul_one] at d₄
    nlinarith
  have hPa : P ≤ a₀ := Nat.div_le_self _ _
  have hh₀ : (0:ℝ) < h := by rw [hh]; exact pow_pos hu₃ _
  have hkq : 0 < k₂*q₀ := by positivity
  have hbig : k₂*q₀ ≤ h := by
    have : (k₂:ℝ)*q₀ ≤ h := by
      rw [hh]
      have : (0:ℝ) < k₂ := by exact_mod_cast hk₂
      calc _ ≤ (k₂:ℝ)*(2*u^80) := by gcongr
        _ ≤ 4*k₂*u^80 := by nlinarith [hup 80]
        _ ≤ _ := d₃
    exact_mod_cast this
  have hdiv : h/(k₂*q₀) ≠ 0 := (Nat.div_pos hbig hkq).ne'
  have hJ₁ : k₂*(2^J₁*q₀) ≤ h := by
    have h₁ : 2^J₁ ≤ h/(k₂*q₀) := Nat.pow_log_le_self 2 hdiv
    have h₂ := (Nat.le_div_iff_mul_le hkq).mp h₁
    calc _ = 2^J₁*(k₂*q₀) := by ring
      _ ≤ _ := h₂
  have hJ₂ : h ≤ 2*k₂*(2^J₁*q₀) := by
    have h₁ : h/(k₂*q₀) < 2^(J₁+1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h₂ := (Nat.div_lt_iff_lt_mul hkq).mp h₁
    refine h₂.le.trans_eq ?_
    ring
  refine ⟨L,a₀,P,q₀,w,J₁,hu,hh,⟨Nat.le_ceil _,by linarith [hup 10]⟩,⟨?_,ha₁⟩,⟨hP₁,hP₂⟩,⟨hP₃,hPa⟩,?_,⟨hq₁,hq₂⟩,⟨Nat.mul_div_le _ _,?_⟩,⟨hJ₁,hJ₂⟩,?_,?_⟩
  · have : u^39*m ≤ (m:ℝ)^a₀*m := by
      calc _ ≤ u^39*u := by gcongr
        _ = u^40 := by ring
        _ ≤ _ := ha₂.le
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hm₀
  · have h₁ : (m:ℝ)^(a₀-P)*(m^P*m) = m^(a₀+1) := by
      rw [← pow_succ,← pow_add]
      congr 1
      omega
    have h₂ : u^35*((m:ℝ)^P*m) ≤ (m:ℝ)^(a₀-P)*(m^P*m) := by
      rw [h₁]
      calc _ ≤ u^35*(u^4*u) := by gcongr
        _ = u^40 := by ring
        _ ≤ _ := ha₂.le
    exact le_of_mul_le_mul_right h₂ (by positivity)
  · have h₁ : h < k₁*(h/k₁+1) := by
      have := Nat.div_add_mod h k₁
      have := Nat.mod_lt h hk₁
      nlinarith
    have h₂ : 1 ≤ h/k₁ := by
      rw [Nat.one_le_div_iff hk₁]
      have : (k₁:ℝ) ≤ h := by
        rw [hh]
        rw [pow_zero,mul_one] at d₂
        have : (0:ℝ) ≤ k₁ := Nat.cast_nonneg _
        linarith
      exact_mod_cast this
    change h ≤ 2*k₁*(h/k₁)
    nlinarith
  · have h₁ : (2:ℝ)^(6*M) ≤ 2^J₁ := by
      have h₂ : (h:ℝ) ≤ 2*k₂*(2^J₁*q₀) := by exact_mod_cast hJ₂
      have h₃ : (0:ℝ) < k₂ := by exact_mod_cast hk₂
      have h₄ : u^80*u^80 ≤ (4*k₂*2^J₁)*u^80 := by
        calc _ = (h:ℝ) := by rw [hh]; ring
          _ ≤ 2*k₂*(2^J₁*(2*u^80)) := h₂.trans (by gcongr)
          _ = _ := by ring
      have h₅ := le_of_mul_le_mul_right h₄ (pow_pos hu₃ 80)
      rw [pow_zero,mul_one] at d₁
      have h₆ := d₁.trans h₅
      exact le_of_mul_le_mul_left h₆ (by positivity)
    exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h₁
  · have h₁ : (2:ℝ)^J₁ ≤ u^160 := by
      rw [← hh]
      have : 2^J₁ ≤ h := by
        have h₂ : 1 ≤ k₂*q₀ := hkq
        calc _ = 2^J₁*1 := by ring
          _ ≤ 2^J₁*(k₂*q₀) := Nat.mul_le_mul_left _ h₂
          _ = k₂*(2^J₁*q₀) := by ring
          _ ≤ _ := hJ₁
      exact_mod_cast this
    have h₂ := Real.log_le_log (by positivity) h₁
    rw [Real.log_pow,Real.log_pow] at h₂
    have h₃ := Real.log_le_sub_one_of_pos (show 0 < u by linarith)
    have h₄ := Real.log_two_gt_d9
    have h₅ : (0:ℝ) ≤ J₁ := Nat.cast_nonneg _
    push_cast at h₂
    nlinarith

end Kpz.ThermalOrder
