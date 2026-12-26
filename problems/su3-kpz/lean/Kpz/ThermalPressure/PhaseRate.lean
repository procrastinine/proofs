import Kpz.ThermalPressure.BallCompare
import Kpz.Profile.LimitComparison

/-!
# The scales of the comparison with the classical profile

With `N` the cube root of the time, the momentum cutoff is `εN` and the
comparison of the phases uses a ball of radius `R/N²`. A small power for
`1/ε` and for `R` makes all the errors small at the same time.
-/

noncomputable section

open Real Filter Kpz.Profile Kpz.ThermalPressure.Ball
open Kpz.ThermalPressure.PhaseModel
open scoped Topology

namespace Kpz.ThermalPressure

/-- The conditions on the scales at one value of `N`. -/
structure PhaseScales (N s δ r₁ : ℝ) : Prop where
  one : 1 ≤ N
  pos : 0 < 4*N^(-s)
  small : 4*N^(-s) < 1/4
  slab : 4/(4*N^(-s)) ≤ N^δ
  cutoff : 4 ≤ 4*N^(-s)*N
  radius : 0 < N^(s/2)/N^2
  bound : N^(s/2)/N^2 ≤ r₁
  resolution : 4*N^(-s)*N ≤ 1/(2*(N^(s/2)/N^2))
  log : scaleLog (N^(s/2)/N^2)^14 ≤ N^(s/4)

lemma phase_scales {s δ r₁ : ℝ} (hs : 0 < s) (hs' : s ≤ 1/10) (hδ : s ≤ δ) (hr : 0 < r₁) :
    ∀ᶠ N : ℝ in atTop, PhaseScales N s δ r₁ := by
  have h₁ : ∀ᶠ N : ℝ in atTop, 64 ≤ N^s :=
    (tendsto_rpow_atTop hs).eventually_ge_atTop 64
  have h₂ : ∀ᶠ N : ℝ in atTop, 1/r₁ ≤ N := eventually_ge_atTop _
  have h₃ : ∀ᶠ N : ℝ in atTop, 3^14 ≤ N^(s/8) :=
    (tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _
  filter_upwards [h₁,h₂,h₃,eventually_ge_atTop (8:ℝ),
    logarithm_absorption 14 (a := s/2) (by positivity)] with N h₁ h₂ h₃ h₄ h₅
  have hN : 0 < N := by linarith
  have hN₁ : 1 ≤ N := by linarith
  have e₁ : N^(-s) = (N^s)⁻¹ := rpow_neg hN.le s
  have hp : 0 < N^s := by positivity
  have e₂ : N^s ≤ N^(1:ℝ) := rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have e₃ : N^(s/2) ≤ N^(1/2:ℝ) := rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have e₄ : N^(1/2:ℝ) ≤ N := by
    conv_rhs => rw [← rpow_one N]
    exact rpow_le_rpow_of_exponent_le hN₁ (by norm_num)
  have e₅ : 1 ≤ N^(s/2) := one_le_rpow hN₁ (by positivity)
  have hrad : 0 < N^(s/2)/N^2 := by positivity
  rw [rpow_one] at e₂
  refine ⟨hN₁,by positivity,?_,?_,?_,hrad,?_,?_,?_⟩
  · rw [e₁,← div_eq_mul_inv,div_lt_iff₀ hp]; linarith
  · rw [mul_comm,div_mul_cancel_right₀ (by norm_num),e₁,inv_inv]
    exact rpow_le_rpow_of_exponent_le hN₁ hδ
  · rw [e₁,mul_assoc]
    have : 1 ≤ (N^s)⁻¹*N := by
      rw [← div_eq_inv_mul,le_div_iff₀ hp]; linarith
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have h₆ : 1 ≤ r₁*N := by rwa [div_le_iff₀ hr,mul_comm] at h₂
    calc _ ≤ N := e₃.trans e₄
      _ ≤ (r₁*N)*N := le_mul_of_one_le_left hN.le h₆
      _ = _ := by ring
  · have h₆ : 4*N^(-s)*N ≤ N/16 := by
      rw [e₁]
      have : (N^s)⁻¹ ≤ 1/64 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) h₁
      nlinarith
    refine h₆.trans ?_
    rw [le_div_iff₀ (by positivity)]
    have h₇ : N/16*(2*(N^(s/2)/N^2)) = N^(s/2)/N/8 := by field_simp; norm_num
    rw [h₇]
    have h₈ : N^(s/2)/N ≤ 1 := (div_le_one hN).mpr (e₃.trans e₄)
    linarith
  · have h₆ : scaleLog (N^(s/2)/N^2) ≤ 3*log (2*N) := by
      unfold scaleLog
      have h₇ : 1/(N^(s/2)/N^2) ≤ N^2 := by
        rw [one_div_div]
        exact div_le_self (by positivity) e₅
      have h₈ := log_le_log (by positivity) h₇
      rw [log_pow] at h₈
      have h₉ : 1 ≤ log (2*N) := by
        rw [le_log_iff_exp_le (by positivity)]
        linarith [exp_one_lt_d9]
      have h₁₀ : log N ≤ log (2*N) := log_le_log hN (by linarith)
      push_cast at h₈
      linarith
    have h₇ : 0 ≤ scaleLog (N^(s/2)/N^2) := by
      refine zero_le_one.trans (scaleLog_one hrad ?_)
      rw [div_le_one (by positivity)]
      nlinarith [e₃.trans e₄]
    calc _ ≤ (3*log (2*N))^14 := pow_le_pow_left₀ h₇ h₆ 14
      _ = 3^14*log (2*N)^14 := by ring
      _ ≤ N^(s/8)*N^(s/2/4) := mul_le_mul h₃ h₅ (by positivity) (by positivity)
      _ = N^(s/4) := by rw [← rpow_add hN]; congr 1; ring

/-- The error of the comparison of the phases at these scales. -/
lemma phase_error {N s δ r₁ x t : ℝ} (h : PhaseScales N s δ r₁) (hs : 0 < s) (hs' : s ≤ 1/10) :
    (errorSize (4*N^(-s)*N) (x*N^2) (t*N^3)*(N^(s/2)/N^2)*scaleLog (N^(s/2)/N^2)^14 +
      1/(N^(s/2)/N^2))/N^2 ≤ 30*(1+|x|+|t|)^2*N^(-(s/4)) := by
  have hN₁ := h.one
  have hN : 0 < N := by linarith
  obtain ⟨T,hT⟩ : ∃ T, T = 1+|x|+|t| := ⟨_,rfl⟩
  have hT₁ : 1 ≤ T := by rw [hT]; linarith [abs_nonneg x,abs_nonneg t]
  have hx : |x| ≤ T := by rw [hT]; linarith [abs_nonneg t]
  have ht : |t| ≤ T := by rw [hT]; linarith [abs_nonneg x]
  obtain ⟨q,hq⟩ : ∃ q, q = N^s := ⟨_,rfl⟩
  have hq₀ : 0 < q := by rw [hq]; positivity
  have hq₁ : 1 ≤ q := by rw [hq]; exact one_le_rpow hN₁ hs.le
  have e₁ : N^(-s) = 1/q := by rw [rpow_neg hN.le,hq,one_div]
  have hsize : errorSize (4*N^(-s)*N) (x*N^2) (t*N^3) ≤ T^2*N^4*(20/q + q^3/N) := by
    have e₂ : 4*N^(-s)*N = 4*N/q := by rw [e₁]; ring
    have hM : 0 < 4*N/q := by positivity
    unfold errorSize
    rw [e₂,abs_mul,abs_mul,abs_of_pos (pow_pos hN 2),abs_of_pos (pow_pos hN 3)]
    have hTT : T ≤ T^2 := by nlinarith
    have hqq : 1/q^2 ≤ 1/q := one_div_le_one_div_of_le hq₀ (by nlinarith)
    have i₁ : |x| * N^2*(4*N/q)^2 ≤ 16*(T^2*N^4/q) := by
      calc _ = |x| * (16*N^4)*(1/q^2) := by ring
        _ ≤ T^2*(16*N^4)*(1/q) := by gcongr; exact hx.trans hTT
        _ = _ := by ring
    have i₂ : |t| * N^3*(4*N/q) ≤ 4*(T^2*N^4/q) := by
      calc _ = |t| * (4*N^4)*(1/q) := by ring
        _ ≤ T^2*(4*N^4)*(1/q) := by gcongr; exact ht.trans hTT
        _ = _ := by ring
    have i₃ : 1+|x| * N^2+|t| * N^3/(4*N/q) ≤ T*N^2*q := by
      have : |t| * N^3/(4*N/q) = |t| * (N^2*q)/4 := by field_simp
      rw [this,hT]
      have j₁ : 1 ≤ N^2*q := by
        have := one_le_pow₀ (n := 2) hN₁
        nlinarith
      have j₂ : |x| * N^2 ≤ |x| * (N^2*q) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hq₁) (abs_nonneg x)
      have j₃ : 0 ≤ |t| * (N^2*q) := by positivity
      nlinarith
    have i₄ : (1+|x| * N^2+|t| * N^3/(4*N/q))^2/(4*N/q) ≤ T^2*N^4*(q^3/N) := by
      rw [div_le_iff₀ hM]
      refine (pow_le_pow_left₀ (by positivity) i₃ 2).trans ?_
      have : T^2*N^4*(q^3/N)*(4*N/q) = 4*(T*N^2*q)^2 := by field_simp
      rw [this]
      nlinarith [sq_nonneg (T*N^2*q)]
    calc _ ≤ 16*(T^2*N^4/q) + 4*(T^2*N^4/q) + T^2*N^4*(q^3/N) := add_le_add (add_le_add i₁ i₂) i₄
      _ = _ := by ring
  have hlog₀ : 0 ≤ scaleLog (N^(s/2)/N^2)^14 := by positivity
  have hmain : errorSize (4*N^(-s)*N) (x*N^2) (t*N^3)*(N^(s/2)/N^2)*
      scaleLog (N^(s/2)/N^2)^14/N^2 ≤ T^2*(20/q+q^3/N)*(N^(s/2)*N^(s/4)) := by
    calc _ ≤ T^2*N^4*(20/q+q^3/N)*(N^(s/2)/N^2)*N^(s/4)/N^2 := by
          gcongr
          exact h.log
      _ = _ := by field_simp
  have k₁ : 1/q*(N^(s/2)*N^(s/4)) = N^(-(s/4)) := by
    rw [← e₁,← rpow_add hN,← rpow_add hN]; congr 1; ring
  have k₂ : q^3/N*(N^(s/2)*N^(s/4)) ≤ N^(-(s/4)) := by
    have : q^3/N = N^(3*s-1) := by
      rw [rpow_sub hN,rpow_one,hq,← rpow_natCast,← rpow_mul hN.le]
      congr 2; push_cast; ring
    rw [this,← rpow_add hN,← rpow_add hN]
    exact rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have k₃ : 1/(N^(s/2)/N^2)/N^2 ≤ N^(-(s/4)) := by
    have : 1/(N^(s/2)/N^2)/N^2 = N^(-(s/2)) := by
      rw [rpow_neg hN.le]; field_simp
    rw [this]
    exact rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have hz : 0 < N^(-(s/4)) := by positivity
  rw [add_div,← hT]
  calc _ ≤ T^2*(20/q+q^3/N)*(N^(s/2)*N^(s/4)) + 1/(N^(s/2)/N^2)/N^2 := add_le_add hmain le_rfl
    _ = T^2*(20*(1/q*(N^(s/2)*N^(s/4))) + q^3/N*(N^(s/2)*N^(s/4))) + 1/(N^(s/2)/N^2)/N^2 := by
        ring
    _ ≤ T^2*(20*N^(-(s/4)) + N^(-(s/4))) + N^(-(s/4)) := by rw [k₁]; gcongr
    _ ≤ _ := by nlinarith [one_le_pow₀ (n := 2) hT₁]

/-- The error of the averaged cost at these scales. -/
lemma average_error {N s δ r₁ T : ℝ} {a : ℕ} (h : PhaseScales N s δ r₁) (hT : 1 ≤ T)
    (ha : a*s ≤ δ/4) (hδ : s ≤ δ) :
    (T/(4*N^(-s)))^a*N^(-(δ/2)) ≤ T^a*N^(-(s/4)) := by
  have hN : 0 < N := by linarith [h.one]
  have h₁ : T/(4*N^(-s)) ≤ T*N^s := by
    rw [rpow_neg hN.le,div_le_iff₀ (by positivity)]
    have : T*N^s*(4*(N^s)⁻¹) = 4*T := by field_simp
    rw [this]; linarith
  have h₀ := h.pos
  calc _ ≤ (T*N^s)^a*N^(-(δ/2)) := by gcongr
    _ = T^a*N^(a*s-δ/2) := by
        rw [mul_pow,← rpow_natCast (N^s),← rpow_mul hN.le,mul_assoc,← rpow_add hN]
        congr 2; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h.one ?_) (by positivity)
        linarith

end Kpz.ThermalPressure
