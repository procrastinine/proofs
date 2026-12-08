import Kpz.Transport.ClockConsequences
import Kpz.Transport.MomentumClockLog
import Kpz.Transport.MomentumClocks

/-! # Quantitative time-average bounds on power-law and critical clock rays -/

noncomputable section
open Real Matrix MeasureTheory Set Filter Topology
namespace Kpz.Transport

open Kpz.Rows

private lemma wave_jordan {k : ℝ} (hk : |k| ≤ 1) : (2/π)*|k| ≤ Dk k := by
  have hD : Dk |k| = Dk k := by
    rcases le_or_gt 0 k with hp | hp
    · rw [abs_of_nonneg hp]
    · simp [abs_of_neg hp,Dk,neg_div]
  exact hD ▸ Dk_ge_jordan (abs_nonneg k) (hk.trans (by linarith [pi_gt_three]))

private lemma abs_small : ∀ᶠ k in 𝓝[≠] (0:ℝ), |k| ≤ 1 :=
  ((continuous_abs.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).eventually_le_const (by norm_num)

theorem average_clock_log_rays {d : ℕ} [NeZero d] (hd : 2 ≤ d) : ∃ c > (0:ℝ),
    ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 → ∀ r : ℝ, 0 < r → r ≤ 1 →
    (∀ᶠ k in 𝓝[≠] 0, (4*c/π^2)*r*log (1/|k|) ≤ averageDeparture q k (clockTime r k)/(k^2*clockTime r k)) ∧
    Tendsto (fun k => averageDeparture q k (clockTime r k)/(k^2*clockTime r k)) (𝓝[≠] 0) atTop := by
  obtain ⟨c,t₀,hc,ht₀,H⟩ := momentum_clock_log hd 1 (by norm_num)
  refine ⟨c,hc,?_⟩
  intro q hH h0 htr r hr hr'
  have hLo : ∀ᶠ k in 𝓝[≠] (0:ℝ), (4*c/π^2)*r*log (1/|k|) ≤ averageDeparture q k (clockTime r k)/(k^2*clockTime r k) := by
    filter_upwards [self_mem_nhdsWithin,abs_small,(clockTime_tendsto hr).eventually_ge_atTop t₀] with k hk hk1 hl
    have hkp := abs_pos.mpr (show k ≠ 0 from hk)
    have ht0 : 0 < clockTime r k := Real.rpow_pos_of_pos hkp _
    have hlog := log_nonneg (ht₀.trans hl)
    have hw : Dk k * clockTime r k ≤ 1 := by
      apply (mul_le_mul_of_nonneg_right (Dk_le_abs k) ht0.le).trans
      change |k| * |k|^(-r) ≤ 1
      nth_rw 1 [← Real.rpow_one |k|]
      rw [← Real.rpow_add hkp]; exact Real.rpow_le_one hkp.le hk1 (by linarith)
    have h := (H q hH h0 htr k _ hl hw).2
    have hj := pow_le_pow_left₀ (mul_nonneg (by positivity) (abs_nonneg k)) (wave_jordan hk1) 2
    rw [mul_pow,div_pow,sq_abs] at hj
    have hlog' : log (clockTime r k) = r*log (1/|k|) := by simp [clockTime,Real.log_rpow hkp,div_eq_mul_inv]
    apply (le_div_iff₀ (mul_pos (sq_pos_of_ne_zero (show k ≠ 0 from hk)) ht0)).mpr
    calc _ = ((2:ℝ)^2/π^2*k^2)*(c*clockTime r k*log (clockTime r k)) := by rw [hlog']; ring
         _ ≤ _ := mul_le_mul_of_nonneg_right hj (mul_nonneg (mul_nonneg hc.le ht0.le) hlog)
         _ = c*Dk k^2*clockTime r k*log (clockTime r k) := by ring
         _ ≤ _ := h
  refine ⟨hLo,?_⟩
  have htop : Tendsto (fun k : ℝ => log (1/|k|)) (𝓝[≠] 0) atTop := by
    simpa [Function.comp_def,one_div,log_inv] using (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsNE_zero)
  exact tendsto_atTop_mono' _ hLo (htop.const_mul_atTop (show 0 < 4*c/π^2*r by positivity))

theorem average_clock_all_rays {d : ℕ} [NeZero d] (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ}
    (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) {r : ℝ} (hr : 0 < r) (hr' : r < 2) :
    Tendsto (fun k => averageDeparture q k (clockTime r k)/(k^2*clockTime r k)) (𝓝[≠] 0) atTop := by
  by_cases h : r ≤ 1
  · obtain ⟨_,_,H⟩ := average_clock_log_rays hd; exact (H q hH h0 htr r hr h).2
  · exact momentum_clock_superdiffusive hd hH h0 htr (lt_of_not_ge h) hr'

private lemma critical_clock_cutoff : ∀ᶠ k in 𝓝[≠] (0:ℝ), (2/π:ℝ)^(3/2:ℝ) ≤ clockTime (3/2) k*freqScale k := by
  filter_upwards [self_mem_nhdsWithin,abs_small] with k hk hle
  have hkp := abs_pos.mpr (show k ≠ 0 from hk)
  have H := Real.rpow_le_rpow (mul_nonneg (by positivity) (abs_nonneg k)) (wave_jordan hle) (by norm_num : (0:ℝ) ≤ 3/2)
  rw [Real.mul_rpow (by positivity) (abs_nonneg k)] at H
  change _ ≤ |k|^(-(3/2:ℝ))*Dk k^(3/2:ℝ)
  rw [Real.rpow_neg hkp.le,← div_eq_inv_mul,le_div_iff₀ (Real.rpow_pos_of_pos hkp _)]
  exact H

/-- The scalar lower bound and growth beyond every power, at the named time
`|k|^(-3/2)`. The same constants work at the dispersion-defined time. -/
theorem named_critical_clocks {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ∃ c A : ℝ, 0 < c ∧ 0 ≤ A ∧ ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
      (∀ᶠ k in 𝓝[≠] 0, c*exp (-A*Phi (waveLog k)) ≤ averageDeparture q k (clockTime (3/2) k) ∧
        c*exp (-A*Phi (waveLog k)) ≤ averageDeparture q k (freqScale k)⁻¹) ∧
      ∀ β : ℝ, 0 < β →
        Tendsto (fun k => averageDeparture q k (clockTime (3/2) k)/|k|^β) (𝓝[≠] 0) atTop ∧
        Tendsto (fun k => averageDeparture q k (freqScale k)⁻¹/|k|^β) (𝓝[≠] 0) atTop := by
  let θ := (2/π:ℝ)^(3/2:ℝ)
  have hθ : 0 < θ := Real.rpow_pos_of_pos (by positivity) _
  have hθ1 : θ ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one pi_pos).mpr (by linarith [pi_gt_three])) (by norm_num)
  have H' : ∀ᶠ k in 𝓝[≠] (0:ℝ), θ ≤ (freqScale k)⁻¹*freqScale k := by
    filter_upwards [eventually_Dk_pos] with k hk
    rw [inv_mul_cancel₀ (show freqScale k ≠ 0 from (Real.rpow_pos_of_pos hk _).ne')]; exact hθ1
  obtain ⟨c,A,hc,hA,H⟩ := momentum_clock_critical hd hθ
  refine ⟨c,A,hc,hA,?_⟩; intro q hH h0 htr
  constructor
  · filter_upwards [H,critical_clock_cutoff,H'] with k h h1 h2
    exact ⟨h q hH h0 htr _ h1,h q hH h0 htr _ h2⟩
  · intro β hβ
    exact ⟨momentum_clock_critical_growth hd hH h0 htr hβ hθ critical_clock_cutoff,
      momentum_clock_critical_growth hd hH h0 htr hβ hθ H'⟩

end Kpz.Transport
