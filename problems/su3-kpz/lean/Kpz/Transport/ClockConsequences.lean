import Kpz.Transport.ClockRepresentation
import Kpz.Transport.MomentsWindow

/-! # Consequences of the single-clock expansion through the two-thirds time scale -/

noncomputable section
open Real Matrix MeasureTheory Set Filter Topology
namespace Kpz.Transport

open Kpz.Rows Kpz.Setting

def clockTime (r k : ℝ) := |k|^(-r)
def clockMoment {d : ℕ} [NeZero d] (q : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :=
  ∑' x : ℤ, (x:ℝ)^2*ct q t x

def ClockError {d : ℕ} [NeZero d] (q : Matrix (Fin d) (Fin d) ℂ) := ∀ k t : ℝ, 0 ≤ t →
  |departure q k t-Dk k^2/2 * clockMoment q t| ≤ Dk k^4*((2/3)*t^3+(4/3)*t^4)

private lemma error_le_fourth {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} (E : ClockError q)
    (k t : ℝ) (ht : 1 ≤ t) : |departure q k t-Dk k^2/2*clockMoment q t| ≤ 2*Dk k^4*t^4 := by
  have hp : t^3 ≤ t^4 := pow_le_pow_right₀ ht (by decide)
  apply (E k t (by linarith)).trans
  calc _ ≤ Dk k^4*(2*t^4) := by gcongr <;> linarith
       _ = _ := by ring

private lemma single_lower {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} (E : ClockError q)
    {c₀ k t : ℝ} (h₀ : 0 < c₀) (ht : 1 ≤ t) (hX : c₀*t*log t ≤ clockMoment q t)
    (hs : Dk k^2*t^3 ≤ (c₀/6)*log t) : (c₀/6)*Dk k^2*t*log t ≤ departure q k t := by
  have h := (abs_le.mp (error_le_fourth E k t ht)).1
  have a := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ Dk k^2/2)
  have b := mul_le_mul_of_nonneg_left hs (by positivity [show 0 ≤ t by linarith] : 0 ≤ 2*Dk k^2*t)
  linarith only [a,b,h]

lemma clockTime_tendsto {r : ℝ} (hr : 0 < r) : Tendsto (clockTime r) (𝓝[≠] 0) atTop := by
  apply (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hr)).comp
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨(by simpa using (continuous_abs.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))),
    (by filter_upwards [self_mem_nhdsWithin] with k hk; exact abs_pos.mpr hk)⟩

private lemma clockTime_short {r k : ℝ} (hr : r ≤ 2/3) (hk : k ≠ 0) (hk1 : |k| ≤ 1) :
    (Dk k)^2*(clockTime r k)^3 ≤ 1 := by
  have hpos := abs_pos.mpr hk
  calc (Dk k)^2 * (clockTime r k)^3 ≤ |k|^2 * (clockTime r k)^3 :=
         mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Dk_nonneg _) (Dk_le_abs _) 2)
           (by dsimp [clockTime]; positivity)
       _ = |k|^(2-3*r:ℝ) := by
         unfold clockTime
         rw [← Real.rpow_mul_natCast hpos.le,← Real.rpow_two,← Real.rpow_add hpos]; congr 1; norm_num; ring
       _ ≤ 1 := Real.rpow_le_one hpos.le hk1 (by linarith)

private lemma Dk_sq_ratio : Tendsto (fun k => (Dk k)^2/k^2) (𝓝[≠] (0:ℝ)) (𝓝 1) := by
  have ha := (continuous_abs.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hz : Tendsto (fun k : ℝ => 1-|k|^2/16) (𝓝[≠] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ((ha.pow 2).div_const 16)
  have hm : Tendsto (fun k : ℝ => Dk k/|k|) (𝓝[≠] 0) (𝓝 1) := by
    have hsmall := ha.eventually_le_const (show |(0:ℝ)| < 2 by norm_num)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hz tendsto_const_nhds _ _
    · filter_upwards [self_mem_nhdsWithin,hsmall] with k hk hk'
      apply (le_div_iff₀ (abs_pos.mpr hk)).mpr
      linarith [Dk_ge k hk']
    · filter_upwards [self_mem_nhdsWithin] with k hk
      exact (div_le_one (abs_pos.mpr hk)).mpr (Dk_le_abs k)
  simpa [div_pow,sq_abs] using hm.pow 2

private lemma clock_relative_bound {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
    (E : ClockError q) {k T c : ℝ} (hk : k ≠ 0) (hc : 0 < c) (ht : 1 < T)
    (hx : c*T*log T ≤ clockMoment q T) (hshort : Dk k^2*T^3 ≤ 1) :
    |departure q k T/(k^2/2*clockMoment q T)-Dk k^2/k^2| ≤ 4/(c*log T) := by
  let X := clockMoment q T
  have hlog := log_pos ht
  have ht0 := zero_lt_one.trans ht
  have hXp : 0 < X := lt_of_lt_of_le (by positivity) hx
  have hkp : 0 < k^2 := sq_pos_of_ne_zero hk
  have hDk : Dk k^2 ≤ k^2 := by simpa using pow_le_pow_left₀ (Dk_nonneg k) (Dk_le_abs k) 2
  have herr := error_le_fourth E k T ht.le
  have h1 : 2*Dk k^4*T^4 ≤ 2*k^2*T := by
    calc _ = (2*Dk k^2*T)*(Dk k^2*T^3) := by ring
         _ ≤ (2*Dk k^2*T)*1 := mul_le_mul_of_nonneg_left hshort (by positivity)
         _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hDk ht0.le]
  have hden : 0 < k^2/2*X := by positivity
  have eqn : departure q k T/(k^2/2*X)-Dk k^2/k^2 =
      (departure q k T-Dk k^2/2*X)/(k^2/2*X) := by field_simp <;> ring
  rw [eqn,abs_div,abs_of_pos hden]
  refine (div_le_div_of_nonneg_right (herr.trans h1) hden.le).trans ?_
  rw [div_le_div_iff₀ hden (mul_pos hc hlog)]
  nlinarith [mul_le_mul_of_nonneg_left hx hkp.le]

structure SingleClockRay {d : ℕ} [NeZero d] (q : Matrix (Fin d) (Fin d) ℂ) (c r : ℝ) : Prop where
  comparison : Tendsto (fun k => departure q k (clockTime r k)/(k^2/2 * clockMoment q (clockTime r k))) (𝓝[≠] 0) (𝓝 1)
  lower : ∀ᶠ k in 𝓝[≠] 0, (4*c/π^2)*r*log (1/|k|) ≤ departure q k (clockTime r k)/(k^2*clockTime r k)
  diverges : Tendsto (fun k => departure q k (clockTime r k)/(k^2*clockTime r k)) (𝓝[≠] 0) atTop

/-- The single-clock error implies the logarithmic lower bound in the full short-clock region,
and the exact relative asymptotic and divergence on all rays `0 < r ≤ 2/3`. -/
theorem single_clock_consequences {d : ℕ} [NeZero d] (hd : 2 ≤ d) :
    ∃ c t₁ : ℝ, 0 < c ∧ ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 → ClockError q →
      (∀ k t : ℝ, t₁ ≤ t → Dk k^2*t^3 ≤ c*log t → c*Dk k^2*t*log t ≤ departure q k t) ∧
      (∀ r : ℝ, 0 < r → r ≤ 2/3 → SingleClockRay q c r) := by
  obtain ⟨a,t₀,ha,hL⟩ := Kpz.Main.superlinear hd
  let c := a/6
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,max 2 t₀,hc,?_⟩
  intro q hH h0 htr E
  have lower (t : ℝ) (ht : max 2 t₀ ≤ t) : a*t*log t ≤ clockMoment q t := by
    have ht0 : 0 ≤ t := by linarith [(le_max_left 2 t₀).trans ht]
    simpa [clockMoment,abs_of_nonneg ht0] using hL q hH h0 htr t (show t₀ ≤ |t| by rw [abs_of_nonneg ht0]; exact (le_max_right ..).trans ht)
  have hCL (k t : ℝ) (ht : max 2 t₀ ≤ t) (hw : Dk k^2*t^3 ≤ c*log t) : c*Dk k^2*t*log t ≤ departure q k t :=
    single_lower E ha (by linarith [(le_max_left 2 t₀).trans ht]) (lower t ht) hw
  refine ⟨hCL,?_⟩
  intro r hr hr'
  have hT := clockTime_tendsto hr
  have hlog := tendsto_log_atTop.comp hT
  have hi := (continuous_abs.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hi1 := hi.eventually_le_const (show |(0:ℝ)| < 1 by norm_num)
  have hsmall : ∀ᶠ k in 𝓝[≠] 0, Dk k^2*(clockTime r k)^3 ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin,hi1] with k hk h₁; exact clockTime_short hr' hk h₁
  have hrel := fun k (hk : k ≠ 0) (hl : max 2 t₀ ≤ clockTime r k) (hsh : Dk k^2*(clockTime r k)^3 ≤ 1) =>
    clock_relative_bound E hk ha (by linarith [(le_max_left 2 t₀).trans hl]) (lower _ hl) hsh
  have hfrac : Tendsto (fun k => 4/(a*log (clockTime r k))) (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact hlog.const_mul_atTop ha
  have hcomp : Tendsto (fun k => departure q k (clockTime r k)/(k^2/2*clockMoment q (clockTime r k)) - Dk k^2/k^2) (𝓝[≠] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ hfrac
    filter_upwards [self_mem_nhdsWithin,hT.eventually_ge_atTop (max 2 t₀),hsmall] with k hk hl hs
    exact hrel k hk hl hs
  have hLo : ∀ᶠ k in 𝓝[≠] 0, (4*c/π^2)*r*log (1/|k|) ≤ departure q k (clockTime r k)/(k^2*clockTime r k) := by
    filter_upwards [self_mem_nhdsWithin,hT.eventually_ge_atTop (max 2 t₀),hsmall,
      hlog.eventually_ge_atTop (1/c),hi1] with k hk hl hs hG hk1
    have hkp := abs_pos.mpr (show k ≠ 0 from hk)
    have ht0 : 0 < clockTime r k := Real.rpow_pos_of_pos hkp (-r)
    have hw : Dk k^2 * clockTime r k^3 ≤ c*log (clockTime r k) := hs.trans (by
      change 1/c ≤ log (clockTime r k) at hG
      exact (by linarith [(div_le_iff₀ hc).mp hG]))
    have H := hCL k _ hl hw
    have Hlog : log (clockTime r k) = r*log (1/|k|) := by simp [clockTime,Real.log_rpow hkp,div_eq_mul_inv] <;> ring
    have hdabs : Dk |k| = Dk k := by
      rcases le_or_gt 0 k with hk' | hk'
      · rw [abs_of_nonneg hk']
      · simp [abs_of_neg hk',Dk,neg_div]
    have hj := Dk_ge_jordan (abs_nonneg k) (hk1.trans (by linarith [pi_gt_three]))
    rw [hdabs] at hj
    have hj2 := pow_le_pow_left₀ (mul_nonneg (by positivity) (abs_nonneg k)) hj 2
    rw [mul_pow,sq_abs] at hj2
    apply (le_div_iff₀ (mul_pos (sq_pos_of_ne_zero (show k ≠ 0 from hk)) ht0)).mpr
    rw [show (4*c/π^2)*r*log (1/|k|) = (4*c/π^2)*log (clockTime r k) by rw [Hlog]; ring]
    have hlog0 : 0 ≤ log (clockTime r k) := log_nonneg (by linarith [(le_max_left 2 t₀).trans hl])
    have HH := mul_le_mul_of_nonneg_right hj2 (show 0 ≤ c*clockTime r k*log (clockTime r k) by exact mul_nonneg (mul_nonneg hc.le ht0.le) hlog0)
    rw [div_pow] at HH
    calc _ = (2^2/π^2*k^2)*(c*clockTime r k*log (clockTime r k)) := by ring
         _ ≤ _ := HH
         _ = c*Dk k^2*clockTime r k*log (clockTime r k) := by ring
         _ ≤ _ := H
  refine ⟨?_,hLo,?_⟩
  · have HH := hcomp.add Dk_sq_ratio
    simpa using HH
  · have hℒ : Tendsto (fun k : ℝ => log (1/|k|)) (𝓝[≠] 0) atTop := by
      simpa [Function.comp_def,one_div,log_inv] using (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsNE_zero)
    exact tendsto_atTop_mono' _ hLo (hℒ.const_mul_atTop (show 0 < 4*c/π^2*r by positivity))

end Kpz.Transport
