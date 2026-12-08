import Mathlib

/-!
# Eventual inequalities between powers and logarithms

Helpers for the "for large `W`" steps of lem:improve and the proof of thm:current.
-/

noncomputable section

open Real Filter Topology

namespace Kpz

/-- `C (log W)^p W^a ≤ D W^b` for large `W`, when `a < b` and `D > 0`. -/
lemma ev_logpow_rpow_le (C : ℝ) (p : ℕ) {a b D : ℝ} (hab : a < b) (hD : 0 < D) :
    ∀ᶠ W : ℝ in atTop, C * Real.log W ^ p * W ^ a ≤ D * W ^ b := by
  have hc : 0 < D / (|C| + 1) := by positivity
  have h := (isLittleO_log_rpow_rpow_atTop (p : ℝ) (sub_pos.mpr hab)).bound hc
  filter_upwards [h, eventually_ge_atTop 1] with W hW hW1
  have hlog : 0 ≤ Real.log W := Real.log_nonneg hW1
  have hW0 : 0 < W := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Real.rpow_natCast] at hW
  have hC : C * Real.log W ^ p * W ^ a ≤ |C| * Real.log W ^ p * W ^ a := by
    gcongr; exact le_abs_self C
  have hWa : 0 ≤ W ^ a := by positivity
  calc C * Real.log W ^ p * W ^ a ≤ |C| * Real.log W ^ p * W ^ a := hC
    _ ≤ |C| * (D / (|C| + 1) * W ^ (b - a)) * W ^ a := by gcongr
    _ = |C| / (|C| + 1) * D * (W ^ (b - a) * W ^ a) := by ring
    _ = |C| / (|C| + 1) * D * W ^ b := by rw [← Real.rpow_add hW0]; ring_nf
    _ ≤ 1 * D * W ^ b := by
        gcongr
        rw [div_le_one (by positivity)]; linarith
    _ = D * W ^ b := by ring

/-- `C W^a ≤ D W^b` for large `W`, when `a < b` and `D > 0`. -/
lemma ev_rpow_le (C : ℝ) {a b D : ℝ} (hab : a < b) (hD : 0 < D) :
    ∀ᶠ W : ℝ in atTop, C * W ^ a ≤ D * W ^ b := by
  filter_upwards [ev_logpow_rpow_le C 0 hab hD] with W hW
  simpa using hW

/-- For `0 < ρ < 1`, `n = ⌈γ log W / log(1/ρ)⌉₊` gives `ρ^n ≤ W^{-γ}`. -/
lemma rho_pow_ceil_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {W γ : ℝ} (hW : 1 ≤ W) :
    ρ ^ (⌈γ * Real.log W / Real.log (1 / ρ)⌉₊) ≤ W ^ (-γ) := by
  set L := Real.log (1 / ρ) with hL
  have hLpos : 0 < L := Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)
  have hlogρ : Real.log ρ = -L := by rw [hL, one_div, Real.log_inv]; ring
  set n := ⌈γ * Real.log W / L⌉₊
  have hn : γ * Real.log W / L ≤ n := Nat.le_ceil _
  have hW0 : 0 < W := by linarith
  rw [Real.rpow_def_of_pos hW0, ← Real.exp_log (pow_pos h0 n), Real.log_pow, hlogρ]
  apply Real.exp_le_exp.mpr
  have : γ * Real.log W ≤ n * L := by rwa [div_le_iff₀ hLpos] at hn
  nlinarith

lemma ceil_le_two_mul {x : ℝ} (hx : 1 ≤ x) : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
  have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
  linarith

lemma le_ceil_real (x : ℝ) : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x

end Kpz
