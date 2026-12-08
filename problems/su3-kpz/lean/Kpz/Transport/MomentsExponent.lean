import Kpz.Transport.MomentsHigh
noncomputable section
open Filter Set MeasureTheory Real Matrix
open scoped Topology
namespace Kpz.Transport

private theorem absWaveLog_ratio : Tendsto (fun k : ℝ => -log |k| / waveLog k) (𝓝[≠] 0) (𝓝 1) := by
  have hc : Tendsto (fun k => log 2 / waveLog k) (𝓝[≠] 0) (𝓝 0) := tendsto_const_nhds.div_atTop waveLog_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun k : ℝ => 1-log 2/waveLog k)
    (h := fun _ : ℝ => 1) (by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hc) tendsto_const_nhds ?_ ?_
  · have hv : ∀ᶠ k in 𝓝 (0:ℝ), |k| < 1 := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))
    filter_upwards [eventually_Dk_pos,waveLog_tendsto.eventually_gt_atTop 0,eventually_nhdsWithin_of_eventually_nhds hv]
      with k hk hL hv
    have hka : 0 < |k| := hk.trans_le (Dk_le_abs k)
    have h := Dk_ge k (by linarith)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hka.le hv.le 2) hka.le
    have hd : |k| ≤ 2*Dk k := by nlinarith
    have hh := log_le_log hka hd
    rw [log_mul (by norm_num) hk.ne', Dk_eq_exp hk, log_exp] at hh
    rw [sub_div' hL.ne', div_le_div_iff_of_pos_right hL]
    linarith
  · filter_upwards [eventually_Dk_pos,waveLog_tendsto.eventually_gt_atTop 0] with k hk hL
    have h := log_le_log hk (Dk_le_abs k)
    conv_lhs at h => rw [Dk_eq_exp hk, log_exp]
    rw [div_le_one hL]; linarith

theorem wave_power_limit {f : ℝ → ℝ} {r l U A B : ℝ} (hl : 0 < l) (hU : 0 < U)
    (h : ∀ᶠ k in 𝓝[≠] (0:ℝ), l*(Dk k)^r*exp (-A*Phi (waveLog k)) ≤ f k ∧
      f k ≤ U*(Dk k)^r*exp (B*Phi (waveLog k))) :
    Tendsto (fun k => log (f k) / log |k|) (𝓝[≠] (0:ℝ)) (𝓝 r) := by
  have hphi := tendsto_Phi_div.comp waveLog_tendsto
  have cv (a C : ℝ) : Tendsto (fun k => -log a / waveLog k + r - C*(Phi (waveLog k)/waveLog k))
      (𝓝[≠] (0:ℝ)) (𝓝 r) := by
    have h0 : Tendsto (fun k => -log a/waveLog k) (𝓝[≠] 0) (𝓝 0) := tendsto_const_nhds.div_atTop waveLog_tendsto
    simpa [Function.comp_def] using (h0.add (tendsto_const_nhds (x := r))).sub (hphi.const_mul C)
  have hlim : Tendsto (fun k => -log (f k)/waveLog k) (𝓝[≠] 0) (𝓝 r) := by
    have hb : ∀ᶠ k in 𝓝[≠] (0:ℝ), -log U / waveLog k+r-B*(Phi (waveLog k)/waveLog k) ≤ -log (f k)/waveLog k ∧
         -log (f k)/waveLog k ≤ -log l/waveLog k+r-(-A)*(Phi (waveLog k)/waveLog k) := by
      filter_upwards [h,eventually_Dk_pos,waveLog_tendsto.eventually_gt_atTop 0] with k hk hd hL
      have hD := Real.rpow_pos_of_pos hd r
      have hlow := mul_pos (mul_pos hl hD) (exp_pos (-A*Phi (waveLog k)))
      have hl' := log_le_log hlow hk.1
      have hu' := log_le_log (hlow.trans_le hk.1) hk.2
      have hlog (a C : ℝ) (ha : 0 < a) : log (a*(Dk k)^r*exp (C*Phi (waveLog k))) =
          log a - r*waveLog k + C*Phi (waveLog k) := by
        rw [log_mul (mul_pos ha hD).ne' (exp_pos _).ne',log_mul ha.ne' hD.ne', Dk_pow_exp hd,log_exp,log_exp]
        ring
      rw [hlog l (-A) hl] at hl'
      rw [hlog U B hU] at hu'
      constructor <;> field_simp [hL] <;> linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (cv U B) (cv l (-A)) (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)
  have hx := hlim.div absWaveLog_ratio (one_ne_zero)
  rw [div_one] at hx
  apply hx.congr'
  filter_upwards [waveLog_tendsto.eventually_gt_atTop 0] with k hL
  change (-log (f k)/waveLog k)/(-log |k|/waveLog k) = _
  field_simp [hL.ne']

end Kpz.Transport
namespace Kpz.LaxChain

open Kpz.Transport

theorem freq_moment_integrable (c : LConsts) (M : ℕ → ℝ) {p : ℝ} (hp : 0 < p)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : LChain c H) (hR : X.Regular M) (k : ℝ) : Integrable (fun ω : ℝ => |ω|^p) (X.S k) := by
  haveI := X.S_prob k
  rcases le_or_gt p 2 with h | h
  · exact integrable_freqMoment_le_two hp.le h (integrable_sq_of_ward (X.I_univ k) (X.ward k))
  obtain ⟨C,HC⟩ := current_power_bound c M (r := p-2) (by linarith)
  let f := fun x : ℝ => ENNReal.ofReal (x^2)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hw : Integrable (fun x : ℝ => |x|^(p-2)) ((X.S k).withDensity f) := by
    rw [show (X.S k).withDensity f = _ from X.ward k]
    exact (HC H X hR k).1.smul_measure ENNReal.ofReal_ne_top
  have hh := (integrable_withDensity_iff_integrable_smul' hf (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hw
  apply hh.congr
  refine ae_of_all _ fun x => ?_
  change (ENNReal.ofReal (x^2)).toReal • |x|^(p-2) = |x|^p
  rw [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  rcases eq_or_ne x 0 with rfl | hn
  · simp [Real.zero_rpow hp.ne']
  rw [← sq_abs x, ← Real.rpow_two, ← Real.rpow_add (abs_pos.mpr hn)]; congr 1; ring

/-- **thm:freq-moments(ii)**: `log m_p(k)/log|k| → min(3p/2, 2)` as `k → 0`, for every `p > 0` and every
regular chain. -/
theorem freq_moment_log_limit (c : LConsts) (M : ℕ → ℝ) {p : ℝ} (hp : 0 < p)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : LChain c H) (hR : X.Regular M) :
    Tendsto (fun k => log (freqMoment (X.S k) p) / log |k|) (𝓝[≠] (0:ℝ)) (𝓝 (min (3*p/2) 2)) := by
  rcases le_or_gt p (4/3) with h | h
  · rw [min_eq_left (by linarith : 3*p/2 ≤ 2)]
    obtain ⟨B,-,T⟩ := freq_upper_critical c
    obtain ⟨A,-,T'⟩ := freq_moment_lower c
    obtain ⟨U,hU,hu⟩ := T p hp h
    obtain ⟨l,hl,hl'⟩ := T' p hp (by linarith)
    apply wave_power_limit hl hU (A := A) (B := B)
    filter_upwards [hu,hl'] with k hu hl
    exact ⟨hl H X,hu H X⟩
  · rw [min_eq_right (by linarith : 2 ≤ 3*p/2)]
    obtain ⟨l,U,hl,hlu,T⟩ := freq_moment_supercritical c M h
    apply wave_power_limit hl (hl.trans_le hlu) (A := 0) (B := 0)
    exact Eventually.of_forall fun k => by simpa using T H X hR k

end Kpz.LaxChain

namespace Kpz.Main

open Kpz.Setting
open Kpz.Transport
variable {d : ℕ} [NeZero d]

theorem frequency_moment_integrable (hd : 2 ≤ d) {p : ℝ} (hp : 0 < p) {q : Matrix (Fin d) (Fin d) ℂ}
    (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) (k : ℝ) : Integrable (fun ω : ℝ => |ω|^p) (Sk q k) := by
  obtain ⟨c,-,hX⟩ := swap_regular hd
  obtain ⟨X,hR,-,hS,-⟩ := hX q hqH hq0 hq
  exact hS ▸ LaxChain.freq_moment_integrable _ _ hp X hR k

theorem frequency_moment_log_limit (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ}
    (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun k => log (freqMoment (Sk q k) p) / log |k|) (𝓝[≠] (0:ℝ)) (𝓝 (min (3*p/2) 2)) := by
  obtain ⟨c,-,hX⟩ := swap_regular hd
  obtain ⟨X,hR,-,hS,-⟩ := hX q hqH hq0 hq
  exact hS ▸ LaxChain.freq_moment_log_limit _ _ hp X hR
end Kpz.Main
