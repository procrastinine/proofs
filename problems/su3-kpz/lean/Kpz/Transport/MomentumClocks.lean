import Kpz.Transport.MomentumClockKernel

/-! Relaxation clocks for all observation times and at the three-halves time scale. -/
noncomputable section
open Matrix Real MeasureTheory Set Filter
open scoped Topology
namespace Kpz.Transport

open Kpz.Setting

private def clockC (b : ℝ) := min (b^2/800) (b/400)

/-- The dispersion and the absolute wavevector are uniformly comparable near zero. -/
private lemma half_abs_eventually : ∀ᶠ k in 𝓝[≠] (0:ℝ), |k|/2 ≤ Dk k := by
  have h₁ := (continuous_abs.tendsto (0:ℝ)).eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1))
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h₁] with k hk
  have h := Dk_ge k (by linarith)
  have hsq := pow_le_pow_left₀ (abs_nonneg k) hk.le 2
  nlinarith [mul_le_mul_of_nonneg_right hsq (abs_nonneg k), abs_nonneg k]

end Kpz.Transport

namespace Kpz.LaxChain

open Kpz.Transport

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {c : LConsts}

private theorem clock_scale (X : LChain c H)
    {k T b ε h : ℝ} (hT : 0 < T) (hb : 0 < b) (hε : 0 < ε) (hh : 0 < h)
    (hfloor : b*ε ≤ ∫ ω in {ω : ℝ | 0 < |ω| ∧ |ω| < h}, |ω| ∂X.S k) :
    clockC b * min (T^2*ε^2) (ε/h) ≤ X.averageDeparture k T := by
  have H := clock_of_first X hT (mul_pos hb hε) hh hfloor
  apply le_trans _ H
  rw [min_mul_of_nonneg _ _ (mul_pos hb hε).le, ← min_div_div_right (by norm_num : (0:ℝ) ≤ 400)]
  have hpos : 0 ≤ clockC b := by dsimp [clockC]; positivity
  apply le_min
  · have H' := mul_le_mul (min_le_left (b^2/800) (b/400)) (min_le_left (T^2*ε^2) (ε/h))
      (le_min (by positivity) (by positivity)) (by positivity)
    dsimp [clockC]; linarith only [H']
  · have H' := mul_le_mul (min_le_right (b^2/800) (b/400)) (min_le_right (T^2*ε^2) (ε/h))
      (le_min (by positivity) (by positivity)) (by positivity)
    dsimp [clockC]; rw [div_eq_mul_inv ε h] at H' ⊢; linarith only [H']

/-- **thm:clocks(i)** for every chain with constants `c`: uniformly for all observation times. -/
theorem momentum_clock_all_times (c : LConsts) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 3/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (X : LChain c H), ∀ T : ℝ, 0 < T →
      C * min (Dk k^3*T^2) ((Dk k)^δ) ≤ X.averageDeparture k T := by
  let b := c.bL/2
  have hb : 0 < b := half_pos c.bL_pos
  obtain ⟨A,-,HW⟩ := freq_window_first c
  refine ⟨clockC b, by dsimp [clockC]; positivity, ?_⟩
  filter_upwards [HW b hb, eventually_Dk_pos, window_le_power A hδ] with k HH hk hw
  intro H' _ _ _ X T hT
  haveI := X.S_prob k
  have he : 0 < freqScale k := Real.rpow_pos_of_pos hk _
  have hi := integrable_abs_of_ward (X.I_univ k) (X.ward k)
  have hl : b * freqScale k ≤ ∫ ω in {ω : ℝ | 0 < |ω| ∧ |ω| < (Dk k)^(3/2-δ)}, |ω| ∂X.S k := by
    have h1 := HH H' X
    rw [show c.bL - b = b by dsimp [b]; ring] at h1
    exact h1.trans (setIntegral_mono_set hi.integrableOn (ae_of_all _ (fun x => abs_nonneg x))
      (ae_of_all _ fun ω hw' => ⟨hw'.1, hw'.2.trans_le hw⟩))
  have hr := clock_scale X hT hb he (Real.rpow_pos_of_pos hk _) hl
  have h1 : freqScale k^2 = Dk k^3 := by dsimp [freqScale]; rw [← Real.rpow_mul_natCast hk.le]; norm_num
  have h2 : freqScale k/(Dk k)^(3/2-δ) = (Dk k)^δ := by
    dsimp [freqScale]; rw [← Real.rpow_sub hk]; congr 1; ring
  rwa [h1,h2,mul_comm (T^2)] at hr

/-- **thm:clocks(iii)** for every chain with constants `c`: subpolynomial current relaxation at critical
time, uniformly in the scale coefficient. -/
theorem momentum_clock_critical (c : LConsts) {θ₀ : ℝ} (hθ : 0 < θ₀) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ (H : Type) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (X : LChain c H), ∀ T : ℝ, θ₀ ≤ T*freqScale k →
      C * exp (-A*Phi (waveLog k)) ≤ X.averageDeparture k T := by
  let b := c.bL/2
  have hb : 0 < b := half_pos c.bL_pos
  obtain ⟨A,hA,H⟩ := freq_window_first c
  have hc : 0 < clockC b := by dsimp [clockC]; positivity
  refine ⟨clockC b*min 1 (θ₀^2),A,by positivity,hA,?_⟩
  filter_upwards [H b hb, eventually_Dk_pos] with k h hk
  intro H' _ _ _ X T hθ'
  have he : 0 < freqScale k := Real.rpow_pos_of_pos hk _
  have hT : 0 < T := pos_of_mul_pos_left (hθ.trans_le hθ') he.le
  have hl := h H' X
  rw [show c.bL-b = b by dsimp [b]; ring] at hl
  have hw : 0 < window A k := mul_pos he (exp_pos _)
  have hr := clock_scale X hT hb he hw hl
  have hq : freqScale k/window A k = exp (-A*Phi (waveLog k)) := by
    dsimp [window]; rw [div_mul_eq_div_div, div_self he.ne', one_div, ← Real.exp_neg]; congr 1; ring
  rw [hq] at hr
  apply le_trans _ hr
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply le_min
  · have hu : exp (-A*Phi (waveLog k)) ≤ 1 :=
      exp_le_one_iff.mpr (by nlinarith [mul_nonneg hA (Phi_nonneg (waveLog k))])
    have hprod := mul_le_mul (min_le_right 1 (θ₀^2)) hu (exp_pos _).le (sq_nonneg _)
    have hs := pow_le_pow_left₀ hθ.le hθ' 2
    rw [mul_pow] at hs; linarith
  · exact mul_le_of_le_one_left (exp_pos _).le (min_le_left _ _)

/-- **thm:clocks(ii)** for every chain with constants `c`: for every superballistic ray of exponent below
two, the normalized time average diverges. -/
theorem momentum_clock_superdiffusive (c : LConsts) (X : LChain c H)
    {r : ℝ} (hr : 1 < r) (hr' : r < 2) :
    Tendsto (fun k : ℝ => X.averageDeparture k (|k|^(-r)) / (k^2*|k|^(-r)))
      (𝓝[≠] 0) atTop := by
  let δ := (2-r)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨C,hc,HH⟩ := momentum_clock_all_times c hδ (by dsimp [δ]; linarith)
  have lim (p : ℝ) (h : p < 0) : Tendsto (fun k : ℝ => |k|^p) (𝓝[≠] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero h).comp tendsto_abs_nhdsNE_zero
  have lim₁ := (lim (1-r) (by linarith)).const_mul_atTop (show 0 < C/8 by positivity)
  have lim₂ := (lim (δ+r-2) (by dsimp [δ]; linarith)).const_mul_atTop
    (show 0 < C*(2:ℝ)^(-δ) by positivity)
  have L : Tendsto (fun k : ℝ => min ((C/8)*|k|^(1-r)) ((C*2^(-δ))*|k|^(δ+r-2))) (𝓝[≠] 0) atTop :=
    tendsto_atTop.mpr fun z => (lim₁.eventually_ge_atTop z).and (lim₂.eventually_ge_atTop z) |>.mono
      (fun _ h => le_min h.1 h.2)
  refine tendsto_atTop_mono' _ ?_ L
  filter_upwards [HH, half_abs_eventually, self_mem_nhdsWithin] with k hl hD hk
  have hx : 0 < |k| := abs_pos.mpr hk
  have hT := Real.rpow_pos_of_pos hx (-r)
  have hk2 := sq_pos_of_ne_zero (show k ≠ 0 from hk)
  have hbound := hl H X (|k|^(-r)) hT
  apply le_trans _ (div_le_div_of_nonneg_right hbound (mul_nonneg hk2.le hT.le))
  rw [mul_min_of_nonneg _ _ hc.le, ← min_div_div_right (mul_nonneg hk2.le hT.le)]
  apply min_le_min
  · rw [le_div_iff₀ (mul_pos hk2 hT)]
    have hD3 := pow_le_pow_left₀ (half_pos hx).le hD 3
    have H' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD3 (sq_nonneg (|k|^(-r)))) hc.le
    apply le_trans _ H'
    apply le_of_eq
    rw [show (1:ℝ)-r=1+(-r) by ring, Real.rpow_add hx, Real.rpow_one, ← sq_abs k]
    ring
  · rw [le_div_iff₀ (mul_pos hk2 hT)]
    have H' := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (half_pos hx).le hD hδ.le) hc.le
    apply le_trans _ H'
    apply le_of_eq
    rw [Real.div_rpow hx.le (by norm_num : (0:ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      ← sq_abs k, ← Real.rpow_natCast |k| 2,
      show |k|^(δ+r-2) = |k|^δ * |k|^r / |k|^((2:ℕ):ℝ) by rw [Real.rpow_sub hx, Real.rpow_add hx]; rfl,
      Real.rpow_neg hx.le]
    field_simp

/-- At every time comparable to or larger than the critical time, the averaged
relaxed fraction dominates every positive power of the wavevector. -/
theorem momentum_clock_critical_growth (c : LConsts) (X : LChain c H)
    {β θ₀ : ℝ} (hβ : 0 < β) (hθ : 0 < θ₀) {T : ℝ → ℝ}
    (hT : ∀ᶠ k in 𝓝[≠] (0:ℝ), θ₀ ≤ T k*freqScale k) :
    Tendsto (fun k : ℝ => X.averageDeparture k (T k)/|k|^β) (𝓝[≠] 0) atTop := by
  obtain ⟨C,A,hc,_,HH⟩ := momentum_clock_critical c hθ
  apply tendsto_atTop_mono' (f₁:=fun k => (C/(2:ℝ)^β)*exp (β*waveLog k-A*Phi (waveLog k)))
  · filter_upwards [HH, hT, half_abs_eventually, eventually_Dk_pos, self_mem_nhdsWithin] with k HK hT hD hk hk0
    have hx := abs_pos.mpr (show k ≠ 0 from hk0)
    have hpos := Real.rpow_pos_of_pos hx β
    have hle := Real.rpow_le_rpow hx.le (by linarith : |k| ≤ 2*Dk k) hβ.le
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hk.le, Dk_pow_exp hk] at hle
    rw [le_div_iff₀ hpos]
    apply le_trans _ (HK H X _ hT)
    apply le_trans (mul_le_mul_of_nonneg_left hle (by positivity))
    apply le_of_eq
    rw [show β*waveLog k-A*Phi (waveLog k) = β*waveLog k + (-A*Phi (waveLog k)) by ring, Real.exp_add,
      neg_mul, Real.exp_neg]; field_simp; rw [← Real.exp_add]; simp
  · exact ((tendsto_exp_growth hβ A).comp waveLog_tendsto).const_mul_atTop (by positivity)

end Kpz.LaxChain

namespace Kpz.Transport

open Kpz.Setting Kpz.LaxChain

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- Uniformly for all observation times, including times beyond the three-halves scale. -/
theorem momentum_clock_all_times (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 3/2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ q : Matrix (Fin d) (Fin d) ℂ,
      qᴴ = q → q ≠ 0 → trace q = 0 → ∀ T : ℝ, 0 < T →
      c * min (Dk k^3*T^2) ((Dk k)^δ) ≤ averageDeparture q k T := by
  obtain ⟨c0,-,hX⟩ := swap_regular hd
  obtain ⟨C,hC,h⟩ := LaxChain.momentum_clock_all_times (toL c0) hδ hδ'
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with k hk
  intro q hH h0 htr T hT
  obtain ⟨X,-,-,-,hct⟩ := hX q hH h0 htr
  rw [averageDeparture_eq X hct]
  exact hk _ X T hT

/-- Subpolynomial current relaxation at critical time, uniformly in the scale coefficient. -/
theorem momentum_clock_critical (hd : 2 ≤ d) {θ₀ : ℝ} (hθ : 0 < θ₀) :
    ∃ c A : ℝ, 0 < c ∧ 0 ≤ A ∧ ∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ q : Matrix (Fin d) (Fin d) ℂ,
      qᴴ = q → q ≠ 0 → trace q = 0 → ∀ T : ℝ, θ₀ ≤ T*freqScale k →
      c * exp (-A*Phi (waveLog k)) ≤ averageDeparture q k T := by
  obtain ⟨c0,-,hX⟩ := swap_regular hd
  obtain ⟨C,A,hC,hA,h⟩ := LaxChain.momentum_clock_critical (toL c0) hθ
  refine ⟨C,A,hC,hA,?_⟩
  filter_upwards [h] with k hk
  intro q hH h0 htr T hT
  obtain ⟨X,-,-,-,hct⟩ := hX q hH h0 htr
  rw [averageDeparture_eq X hct]
  exact hk _ X T hT

/-- For every superballistic ray of exponent below two, the normalized time average diverges. -/
theorem momentum_clock_superdiffusive (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {r : ℝ} (hr : 1 < r) (hr' : r < 2) :
    Tendsto (fun k : ℝ => averageDeparture q k (|k|^(-r)) / (k^2*|k|^(-r)))
      (𝓝[≠] 0) atTop := by
  obtain ⟨c0,-,hX⟩ := swap_regular hd
  obtain ⟨X,-,-,-,hct⟩ := hX q hH h0 htr
  simp_rw [averageDeparture_eq X hct]
  exact LaxChain.momentum_clock_superdiffusive _ X hr hr'

/-- At every time comparable to or larger than the critical time, the averaged
relaxed fraction dominates every positive power of the wavevector. -/
theorem momentum_clock_critical_growth (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0)
    {β θ₀ : ℝ} (hβ : 0 < β) (hθ : 0 < θ₀) {T : ℝ → ℝ}
    (hT : ∀ᶠ k in 𝓝[≠] (0:ℝ), θ₀ ≤ T k*freqScale k) :
    Tendsto (fun k : ℝ => averageDeparture q k (T k)/|k|^β) (𝓝[≠] 0) atTop := by
  obtain ⟨c0,-,hX⟩ := swap_regular hd
  obtain ⟨X,-,-,-,hct⟩ := hX q hH h0 htr
  simp_rw [averageDeparture_eq X hct]
  exact LaxChain.momentum_clock_critical_growth _ X hβ hθ hT

end Kpz.Transport
