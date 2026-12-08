import Kpz.Transport.MomentsLow
import Kpz.Transport.BondRegular
import Kpz.LaxChain.FreqTail
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
open Filter Set MeasureTheory Real Matrix
open scoped Topology
namespace Kpz.Transport

theorem punctured_first_eq (μ : Measure ℝ) (w : ℝ) :
    (∫ ω in {ω : ℝ | 0 < |ω| ∧ |ω| < w}, |ω| ∂μ) = ∫ ω in {ω : ℝ | |ω| < w}, |ω| ∂μ := by
  have hm : MeasurableSet {ω : ℝ | |ω| < w} := measurableSet_lt continuous_abs.measurable measurable_const
  have hm' : MeasurableSet {ω : ℝ | 0 < |ω| ∧ |ω| < w} := (measurableSet_lt (measurable_const (a := (0:ℝ))) continuous_abs.measurable).inter hm
  rw [← integral_indicator hm, ← integral_indicator hm']
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  by_cases hω : ω = 0
  · subst ω; simp [Set.indicator_apply]
  · simp [Set.indicator_apply, hω]

theorem lower_on_band {μ : Measure ℝ} [IsFiniteMeasure μ] {a w p : ℝ}
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hi : Integrable (fun x : ℝ => |x|^p) μ) :
    a^p * (μ {ω : ℝ | a < |ω| ∧ |ω| < w}).toReal ≤ freqMoment μ p := by
  let B := {ω : ℝ | a < |ω| ∧ |ω| < w}
  have hm : MeasurableSet B := (measurableSet_lt measurable_const continuous_abs.measurable).inter
    (measurableSet_lt continuous_abs.measurable measurable_const)
  calc _ = ∫ _ in B, a^p ∂μ := by rw [setIntegral_const,smul_eq_mul,mul_comm]; rfl
    _ ≤ ∫ ω in B, |ω|^p ∂μ := setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hm
      (fun ω hw => Real.rpow_le_rpow ha hw.1.le hp)
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun _ => Real.rpow_nonneg (abs_nonneg _) _)

end Kpz.Transport
namespace Kpz.LaxChain

open Kpz.Transport

lemma sqrt_cube_eq_freqScale {k : ℝ} (hk : 0 ≤ Dk k) : Real.sqrt (Dk k) ^ 3 = freqScale k := by
  rw [sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hk]; norm_num [freqScale]

lemma sqrt_cube_mul_eq_window (A : ℝ) {k : ℝ} (hk : 0 ≤ Dk k) :
    Real.sqrt (Dk k) ^ 3 * Real.exp (A * Phi (Real.log (1 / Dk k))) = window A k := by
  rw [sqrt_cube_eq_freqScale hk]; rfl

lemma eventually_Dk_small {D₀ : ℝ} (hD₀ : 0 < D₀) : ∀ᶠ k in 𝓝[≠] (0:ℝ), 0 < Dk k ∧ Dk k ≤ D₀ := by
  filter_upwards [eventually_Dk_pos, Dk_tendsto_zero.eventually (gt_mem_nhds hD₀)] with k hk hk'
  exact ⟨hk, hk'.le⟩

/-- thm:freq-moments(iv), first claim, with the window `window A k = D_k^{3/2} e^{AΦ(log(1/D_k))}`. -/
theorem freq_window_first (c : LConsts) : ∃ A : ℝ, 0 ≤ A ∧ ∀ η : ℝ, 0 < η →
    ∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (X : LChain c H),
    (c.bL-η)*freqScale k ≤ ∫ ω in {ω : ℝ | 0 < |ω| ∧ |ω| < Transport.window A k}, |ω| ∂X.S k := by
  obtain ⟨A,hA,T⟩ := freq_moments_iv_sharp c
  refine ⟨A,hA,fun η hη => ?_⟩
  obtain ⟨D₀,hD₀,h⟩ := T η hη
  filter_upwards [eventually_Dk_small hD₀] with k hk
  intro H _ _ _ X
  have h' := h H X k hk.1 hk.2
  rw [sqrt_cube_mul_eq_window A hk.1.le, sqrt_cube_eq_freqScale hk.1.le] at h'
  rw [punctured_first_eq]
  exact h'

/-- thm:freq-moments(v), lower bound with a loss, for `0 < p ≤ 2`. -/
theorem freq_moment_lower (c : LConsts) : ∃ A : ℝ, 0 ≤ A ∧ ∀ p : ℝ, 0 < p → p ≤ 2 →
    ∃ l : ℝ, 0 < l ∧ ∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ (H : Type) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (X : LChain c H),
    l*(Dk k)^(3*p/2)*exp (-A*Phi (waveLog k)) ≤ freqMoment (X.S k) p := by
  obtain ⟨A,hA,T⟩ := freq_moments_iv_band c
  have hb := c.bL_pos
  let a := c.bL/2
  have ha : 0 < a := half_pos hb
  have hab : a < c.bL := half_lt_self hb
  refine ⟨A,hA,fun p hp hp' => ⟨a^p*((c.bL-a)/2), by positivity, ?_⟩⟩
  obtain ⟨D₀,hD₀,hw⟩ := T a ha hab
  filter_upwards [eventually_Dk_small hD₀] with k hk
  intro H _ _ _ X
  haveI := X.S_prob k
  have hi := integrable_freqMoment_le_two hp.le hp' (integrable_sq_of_ward (X.I_univ k) (X.ward k))
  have hl := lower_on_band (μ := X.S k) (w := Transport.window A k) (a := a*freqScale k)
    (mul_nonneg ha.le (Real.rpow_nonneg hk.1.le _)) hp.le hi
  have hwk := hw H X k hk.1 hk.2
  rw [sqrt_cube_mul_eq_window A hk.1.le, sqrt_cube_eq_freqScale hk.1.le,
    show Real.exp (-(A * Phi (Real.log (1 / Dk k)))) = exp (-A*Phi (waveLog k)) by rw [neg_mul]; rfl]
    at hwk
  have he : (a*freqScale k)^p = a^p*(Dk k)^(3*p/2) := by
    rw [freqScale, Real.mul_rpow ha.le (Real.rpow_nonneg hk.1.le _), ← Real.rpow_mul hk.1.le]; congr 2; ring
  have hh := mul_le_mul_of_nonneg_left hwk (Real.rpow_nonneg (mul_nonneg ha.le
    (show 0 ≤ freqScale k from Real.rpow_nonneg hk.1.le _)) p)
  apply le_trans _ (hh.trans hl)
  rw [he]; apply le_of_eq; ring

/-- thm:freq-moments(v), lower bound without loss for `1 ≤ p ≤ 2` (Jensen). -/
theorem freq_moment_lower_jensen (c : LConsts) {p : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2) :
    ∃ l : ℝ, 0 < l ∧ ∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ (H : Type) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] (X : LChain c H),
    l*(Dk k)^(3*p/2) ≤ freqMoment (X.S k) p := by
  obtain ⟨A,hA,T⟩ := freq_window_first c
  have hb := c.bL_pos
  refine ⟨(c.bL/2)^p, by positivity, ?_⟩
  filter_upwards [T (c.bL/2) (half_pos hb),eventually_Dk_pos] with k hw hk
  intro H _ _ _ X
  haveI := X.S_prob k
  have hs := X.ward k
  have ht := X.I_univ k
  have hi := integrable_abs_of_ward ht hs
  have hj := integrable_freqMoment_le_two (zero_le_one.trans hp) hp' (integrable_sq_of_ward ht hs)
  have h := (hw H X).trans (setIntegral_le_integral hi (ae_of_all _ fun x => abs_nonneg x))
  rw [show c.bL-c.bL/2=c.bL/2 by ring] at h
  have hh := Real.rpow_le_rpow (mul_nonneg (half_pos hb).le (Real.rpow_nonneg hk.le _)) h (zero_le_one.trans hp)
  have hJ := (convexOn_rpow hp).map_integral_le (by exact (Real.continuous_rpow_const (q := p) (zero_le_one.trans hp)).continuousOn)
    isClosed_Ici (ae_of_all _ fun ω => abs_nonneg ω) hi hj
  apply le_trans _ (hh.trans hJ)
  change _ ≤ ((c.bL/2)*freqScale k)^p
  rw [freqScale,Real.mul_rpow (half_pos hb).le (Real.rpow_nonneg hk.le _), ← Real.rpow_mul hk.le]
  apply le_of_eq; congr 2; ring

end Kpz.LaxChain

namespace Kpz.Main

open Kpz.Fibre Kpz.Setting
open Kpz.Transport
variable {d : ℕ} [NeZero d]

theorem frequency_window_first (hd : 2 ≤ d) : ∃ A : ℝ, 0 ≤ A ∧ ∀ η : ℝ, 0 < η →
    ∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
    (bd d-η)*freqScale k ≤ ∫ ω in {ω : ℝ | 0 < |ω| ∧ |ω| < Transport.window A k}, |ω| ∂Sk q k := by
  obtain ⟨c,hcd,hX⟩ := swap_regular hd
  obtain ⟨A,hA,T⟩ := LaxChain.freq_window_first (LaxChain.toL c)
  refine ⟨A,hA,fun η hη => ?_⟩
  filter_upwards [T η hη] with k h
  intro q hqH hq0 hq
  obtain ⟨X,-,-,hS,-⟩ := hX q hqH hq0 hq
  have h' := h (Kf d) X
  rw [LaxChain.bL_toL, hcd, hS] at h'
  exact h'

theorem frequency_first_liminf (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∀ η : ℝ, 0 < η → ∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
    bd d-η ≤ (∫ ω in {ω : ℝ | 0 < |ω| ∧ |ω| < (Dk k)^(3/2-δ)}, |ω| ∂Sk q k) / freqScale k := by
  obtain ⟨A,hA,T⟩ := frequency_window_first hd
  intro η hη
  filter_upwards [T η hη, eventually_Dk_pos, window_le_power A hδ] with k h hk hw
  intro q hqH hq0 hq
  haveI := (swapBond d).Sk_prob hqH hq0 hq k
  have hi := integrable_abs_of_ward (Ik_univ hqH hq0 hq k) (Sk_ward hqH hq0 hq k)
  rw [le_div_iff₀ (show 0 < freqScale k from Real.rpow_pos_of_pos hk _)]
  apply (h q hqH hq0 hq).trans
  apply setIntegral_mono_set hi.integrableOn (ae_of_all _ (fun x => abs_nonneg x))
  exact ae_of_all _ fun ω hw' => ⟨hw'.1,hw'.2.trans_le hw⟩

theorem frequency_moment_lower (hd : 2 ≤ d) : ∃ A : ℝ, 0 ≤ A ∧ ∀ p : ℝ, 0 < p → p ≤ 2 →
    ∃ l : ℝ, 0 < l ∧ ∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
    l*(Dk k)^(3*p/2)*exp (-A*Phi (waveLog k)) ≤ freqMoment (Sk q k) p := by
  obtain ⟨c,-,hX⟩ := swap_regular hd
  obtain ⟨A,hA,T⟩ := LaxChain.freq_moment_lower (LaxChain.toL c)
  refine ⟨A,hA,fun p hp hp' => ?_⟩
  obtain ⟨l,hl,h⟩ := T p hp hp'
  refine ⟨l,hl,?_⟩
  filter_upwards [h] with k h
  intro q hqH hq0 hq
  obtain ⟨X,-,-,hS,-⟩ := hX q hqH hq0 hq
  exact hS ▸ h (Kf d) X

theorem frequency_moment_lower_jensen (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2) :
    ∃ l : ℝ, 0 < l ∧ ∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
    l*(Dk k)^(3*p/2) ≤ freqMoment (Sk q k) p := by
  obtain ⟨c,-,hX⟩ := swap_regular hd
  obtain ⟨l,hl,h⟩ := LaxChain.freq_moment_lower_jensen (LaxChain.toL c) hp hp'
  refine ⟨l,hl,?_⟩
  filter_upwards [h] with k h
  intro q hqH hq0 hq
  obtain ⟨X,-,-,hS,-⟩ := hX q hqH hq0 hq
  exact hS ▸ h (Kf d) X

theorem frequency_moment_upper_subcritical (hd : 2 ≤ d) : ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℝ, 0 < p → p ≤ 4/3 →
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
    freqMoment (Sk q k) p ≤ U*(Dk k)^(3*p/2)*exp (B*Phi (waveLog k)) := by
  obtain ⟨c,-,hX⟩ := swap_regular hd
  obtain ⟨B,hB,T⟩ := freq_upper_critical (LaxChain.toL c)
  refine ⟨B,hB,fun p hp hp' => ?_⟩
  obtain ⟨U,hU,hu⟩ := T p hp hp'
  refine ⟨U,hU,?_⟩
  filter_upwards [hu] with k h
  intro q hqH hq0 hq
  obtain ⟨X,-,-,hS,-⟩ := hX q hqH hq0 hq
  exact hS ▸ h (Kf d) X
end Kpz.Main
