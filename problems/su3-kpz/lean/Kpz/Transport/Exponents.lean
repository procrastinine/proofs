import Kpz.Main

/-! Logarithmic growth exponents of the two concrete transport observables. -/

noncomputable section
open Filter Topology Real Matrix MeasureTheory

namespace Kpz

open Kpz.Rows Kpz.Setting

theorem tendsto_Phi_div : Tendsto (fun L : ℝ => Phi L / L) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨L₀, hL⟩ := Phi_little_o (half_pos hε)
  filter_upwards [eventually_ge_atTop L₀, eventually_gt_atTop (0 : ℝ)] with L h₀ hpos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Phi_nonneg _) hpos.le)]
  exact (div_le_iff₀ hpos |>.mpr (hL L h₀)).trans_lt (half_lt_self hε)

/-- A two-sided power bound with the manuscript's subpolynomial corrections fixes
the logarithmic growth exponent. The coefficients of the two corrections may differ. -/
theorem log_power_limit {f : ℝ → ℝ} {p a b A B : ℝ} (ha : 0 < a)
    (h : ∀ᶠ t in atTop, a * t ^ p * exp (-A * Phi (log t)) ≤ f t ∧
      f t ≤ b * t ^ p * exp (B * Phi (log t))) :
    Tendsto (fun t => log (f t) / log t) atTop (𝓝 p) := by
  have hphi := tendsto_Phi_div.comp Real.tendsto_log_atTop
  have conv (c D : ℝ) : Tendsto (fun t : ℝ => c / log t + p + D * (Phi (log t) / log t))
      atTop (𝓝 p) := by
    have h₁ : Tendsto (fun t : ℝ => c / log t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa using (h₁.add (tendsto_const_nhds (x := p))).add
      ((tendsto_const_nhds (x := D)).mul hphi)
  have hs : ∀ᶠ t in atTop, log a / log t + p + (-A) * (Phi (log t) / log t)
      ≤ log (f t) / log t ∧ log (f t) / log t ≤ log b / log t + p + B * (Phi (log t) / log t) := by
    filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with t ht h₁
    have ht0 : 0 < t := by linarith
    have hl := Real.log_pos h₁
    have htp := Real.rpow_pos_of_pos ht0 p
    have hlow : 0 < a * t ^ p * exp (-A * Phi (log t)) := by positivity
    have hf := hlow.trans_le ht.1
    have hb : 0 < b := by
      have H := hf.trans_le ht.2
      exact pos_of_mul_pos_left (pos_of_mul_pos_left H (exp_pos _).le) htp.le
    have lg (c D : ℝ) (hc : 0 < c) : log (c * t ^ p * exp (D * Phi (log t))) / log t =
        log c / log t + p + D * (Phi (log t) / log t) := by
      rw [Real.log_mul (mul_pos hc htp).ne' (exp_pos _).ne',
        Real.log_mul hc.ne' htp.ne', Real.log_rpow ht0, Real.log_exp]
      field_simp
    constructor
    · rw [← lg a (-A) ha]
      exact div_le_div_of_nonneg_right (Real.log_le_log hlow ht.1) hl.le
    · rw [← lg b B hb]
      exact div_le_div_of_nonneg_right (Real.log_le_log hf ht.2) hl.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (conv (log a) (-A)) (conv (log b) B)
    (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2)

namespace Main

variable {d : ℕ} [NeZero d]

/-- The second-moment transport exponent of the concrete permutation chain. -/
theorem second_moment_log_limit (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ}
    (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) :
    Tendsto (fun t : ℝ => log (∑' x : ℤ, (x : ℝ) ^ 2 * ct q t x) / log t)
      atTop (𝓝 ((4 : ℝ) / 3)) := by
  obtain ⟨a, A, ha, _, hlo⟩ := second_moment_lower hd
  obtain ⟨b, _, hhi⟩ := second_moment hd
  apply log_power_limit ha (A := A) (b := b) (B := b)
  filter_upwards [eventually_ge_atTop (exp 1)] with t ht
  exact ⟨hlo q hqH hq0 hq t ht, hhi q hqH hq0 hq t ht⟩

/-- The logarithmic growth exponent of the integrated bond-current variance. -/
theorem bond_variance_log_limit (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ}
    (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) :
    Tendsto (fun t : ℝ => log (‖∫ u in (0 : ℝ)..t, U u (xv q)‖ ^ 2) / log t)
      atTop (𝓝 ((2 : ℝ) / 3)) := by
  obtain ⟨a, A, t₀, ha, hb⟩ := bond_variance hd
  exact log_power_limit ha ((eventually_ge_atTop t₀).mono fun t ht => hb q hqH hq0 hq t ht)

end Main
end Kpz
