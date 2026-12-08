import Kpz.Transport.MomentsWindow
noncomputable section
open Filter Set MeasureTheory Real Matrix
open scoped Topology
namespace Kpz.Transport

theorem window_band {μ : Measure ℝ} [IsProbabilityMeasure μ] (hi : Integrable abs μ)
    {b a ε W : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (hW : 0 < W)
    (hl : ((b+a)/2)*ε ≤ ∫ ω in {ω : ℝ | |ω| < ε*W}, |ω| ∂μ) :
    (b-a)/2/W ≤ (μ {ω : ℝ | a*ε < |ω| ∧ |ω| < ε*W}).toReal := by
  let L := {ω : ℝ | |ω| < ε*W}
  let B := {ω : ℝ | a*ε < |ω| ∧ |ω| < ε*W}
  have hmL : MeasurableSet L := measurableSet_lt continuous_abs.measurable measurable_const
  have hmB : MeasurableSet B := (measurableSet_lt measurable_const continuous_abs.measurable).inter hmL
  have hsub : B ⊆ L := fun _ h => h.2
  have hs := setIntegral_sdiff hmB hi.integrableOn hsub (μ := μ)
  have hu : ∫ ω in L \ B, |ω| ∂μ ≤ a*ε := by
    calc _ ≤ ∫ _ in L \ B, a*ε ∂μ := setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn
            (hmL.diff hmB) (fun k hk => le_of_not_gt (fun h => hk.2 ⟨h,hk.1⟩))
      _ ≤ _ := by rw [setIntegral_const, smul_eq_mul]; exact mul_le_of_le_one_left (mul_nonneg ha hε.le) (by simpa [Measure.real] using measureReal_le_one (μ := μ) (s := L \ B))
  have hu' : ∫ ω in B, |ω| ∂μ ≤ (μ B).toReal*(ε*W) := by
    calc _ ≤ ∫ _ in B, ε*W ∂μ := setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn
            hmB (fun k hk => hk.2.le)
      _ = _ := by rw [setIntegral_const, smul_eq_mul]; rfl
  change _ ≤ ∫ ω in L, |ω| ∂μ at hl
  apply (div_le_iff₀ hW).mpr
  apply le_of_mul_le_mul_right _ hε
  linarith

theorem window_le_power (A : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in 𝓝[≠] (0:ℝ), window A k ≤ (Dk k)^(3/2-δ) := by
  filter_upwards [eventually_Dk_pos, ((tendsto_exp_loss hδ A).comp waveLog_tendsto).eventually
    (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with k hk hh
  change exp (-δ*waveLog k + A*Phi (waveLog k)) < 1 at hh
  have h := exp_lt_one_iff.mp hh
  rw [window, freqScale, Dk_pow_exp hk, Dk_pow_exp hk, ← exp_add, exp_le_exp]
  linarith

theorem tail_decay {c : Consts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : Chain c H) {δ : ℝ} (hδ : 0 < δ) (hd' : δ < 3/2) :
    Tendsto (fun k => ((X.S k) {ω : ℝ | (Dk k)^(3/2-δ) ≤ |ω|}).toReal) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := tail_probability c
  let s := 3/2-δ
  have hs : 0 < s := sub_pos.mpr hd'
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ ?_
    (g := fun k => C * exp (-(4*δ/3)*waveLog k + (2*C)*Phi (waveLog k)))
  · filter_upwards [eventually_Dk_pos, waveLog_tendsto.eventually_ge_atTop (1/s)] with k hk hL
    let L := waveLog k
    have hLs : 1 ≤ s*L := by rw [div_le_iff₀ hs] at hL; linarith
    have hL0 : 0 ≤ L := (by positivity : 0 ≤ 1/s).trans hL
    have he := Dk_pow_exp hk s
    have hh : (Dk k)^s ≤ exp (-1) := by rw [he,exp_le_exp]; linarith
    have h' := h H X k ((Dk k)^s) (Real.rpow_pos_of_pos hk _) hh
    have hE : log (1/(Dk k)^s) = s*L := by rw [he, one_div, ← exp_neg, log_exp]; ring
    have hP : Phi (s*L) ≤ 2*Phi L := (Phi_mono (by linarith) (mul_le_mul_of_nonneg_right (by dsimp [s]; linarith) hL0)).trans (Phi_two_mul hL0)
    refine h'.trans ?_
    rw [hE, he, ← exp_mul, Dk_eq_exp hk, sq]
    simp only [mul_assoc, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ hC
    apply exp_le_exp.mpr
    have h' := mul_le_mul_of_nonneg_left hP hC
    dsimp only [s,L] at *
    linarith
  · simpa [Function.comp_def] using ((tendsto_exp_loss (show 0<4*δ/3 by linarith) (2*C)).comp waveLog_tendsto).const_mul C

def absQuantile (μ : Measure ℝ) (q : ℝ) := sInf {v : ℝ | 0 ≤ v ∧ q ≤ (μ {ω : ℝ | |ω| ≤ v}).toReal}

theorem tail_quantile {c : Consts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (X : Chain c H) {δ q : ℝ} (hδ : 0 < δ) (hd' : δ < 3/2) (hq : q < 1) :
    ∀ᶠ k in 𝓝[≠] (0:ℝ), absQuantile (X.S k) q ≤ (Dk k)^(3/2-δ) := by
  filter_upwards [(tail_decay X hδ hd').eventually (gt_mem_nhds (sub_pos.mpr hq))] with k h
  haveI := X.S_prob k
  let v := (Dk k)^(3/2-δ)
  have hw : MeasurableSet {ω : ℝ | |ω| < v} := measurableSet_lt continuous_abs.measurable measurable_const
  have hcompl : {ω : ℝ | |ω| < v}ᶜ = {ω : ℝ | v ≤ |ω|} := by ext; simp
  have hs := measureReal_compl (μ := X.S k) hw
  rw [hcompl] at hs
  unfold absQuantile
  apply csInf_le (s := {v : ℝ | 0 ≤ v ∧ q ≤ ((X.S k) {ω : ℝ | |ω| ≤ v}).toReal}) ⟨0,fun _ h => h.1⟩
  refine ⟨Real.rpow_nonneg (Dk_nonneg k) _, ?_⟩
  have hmono := measureReal_mono (μ := X.S k) (show {ω : ℝ | |ω| < v} ⊆ {ω : ℝ | |ω| ≤ v} from fun x h => show |x| ≤ v from (show |x| < v from h).le)
  change ((X.S k) {ω : ℝ | v ≤ |ω|}).toReal < 1-q at h
  simp only [probReal_univ, Measure.real] at hs hmono
  simp only [measure_univ, ENNReal.toReal_one] at hs
  change q ≤ ((X.S k) {ω : ℝ | |ω| ≤ v}).toReal
  linarith
end Kpz.Transport

namespace Kpz.Main

open Kpz.Fibre Kpz.Setting
open Kpz.Transport
variable {d : ℕ} [NeZero d]

theorem frequency_tail (hd : 2 ≤ d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Matrix (Fin d) (Fin d) ℂ,
    qᴴ = q → q ≠ 0 → trace q = 0 → ∀ k h : ℝ, 0 < h → h ≤ exp (-1) →
    ((Sk q k) {ω : ℝ | h ≤ |ω|}).toReal ≤ C*(Dk k)^2*h^(-(4:ℝ)/3)*exp (C*Phi (log (1/h))) := by
  obtain ⟨c,-,hX⟩ := exists_concrete_chain hd
  obtain ⟨C,hC,T⟩ := tail_probability c
  refine ⟨C,hC,fun q hqH hq0 hq k h hp he => ?_⟩
  obtain ⟨X,-,hS,-⟩ := hX q hqH hq0 hq
  simpa only [hS] using T (Kf d) X k h hp he

theorem frequency_tail_decay (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 3/2) :
    Tendsto (fun k => ((Sk q k) {ω : ℝ | (Dk k)^(3/2-δ) ≤ |ω|}).toReal) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  obtain ⟨c,-,hX⟩ := exists_concrete_chain hd
  obtain ⟨X,-,hS,-⟩ := hX q hqH hq0 hq
  simpa only [hS] using tail_decay X hδ hδ'

theorem frequency_quantile (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q) (hq0 : q ≠ 0)
    (hq : trace q = 0) {δ z : ℝ} (hδ : 0 < δ) (hδ' : δ < 3/2) (hz : z < 1) :
    ∀ᶠ k in 𝓝[≠] (0:ℝ), absQuantile (Sk q k) z ≤ (Dk k)^(3/2-δ) := by
  obtain ⟨c,-,hX⟩ := exists_concrete_chain hd
  obtain ⟨X,-,hS,-⟩ := hX q hqH hq0 hq
  simpa only [hS] using tail_quantile X hδ hδ' hz

theorem frequency_window (hd : 2 ≤ d) : ∃ A : ℝ, 0 ≤ A ∧ ∀ a : ℝ, 0 < a → a < bd d →
    ∀ᶠ k in 𝓝[≠] (0:ℝ), ∀ q : Matrix (Fin d) (Fin d) ℂ, qᴴ = q → q ≠ 0 → trace q = 0 →
    (bd d-a)/2*exp (-A*Phi (waveLog k)) ≤
       ((Sk q k) {ω : ℝ | a*freqScale k < |ω| ∧ |ω| < Transport.window A k}).toReal := by
  obtain ⟨c,hcd,hX⟩ := exists_concrete_chain hd
  obtain ⟨A,hA,T⟩ := sharp_window c
  refine ⟨A,hA,fun a ha hab => ?_⟩
  filter_upwards [eventually_Dk_pos, T ((bd d-a)/2) (by linarith)] with k hk h
  intro q hqH hq0 hq
  obtain ⟨X,-,hS,-⟩ := hX q hqH hq0 hq
  haveI := X.S_prob k
  have hw := h (Kf d) X
  rw [hcd, show bd d - (bd d-a)/2 = (bd d+a)/2 by ring] at hw
  have hl := window_band (integrable_abs_of_ward (X.I_univ k) (X.ward k)) (Real.rpow_pos_of_pos hk (3/2)) ha.le (exp_pos _) hw
  rw [hS] at hl
  simpa only [Transport.window,freqScale,neg_mul,exp_neg,div_eq_mul_inv] using hl

theorem frequency_window_growth (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ = q)
    (hq0 : q ≠ 0) (hq : trace q = 0) {a δ β : ℝ} (ha : 0 < a) (ha' : a < bd d) (hδ : 0 < δ)
    (hβ : 0 < β) :
    Tendsto (fun k => (Dk k)^(-β) * ((Sk q k) {ω : ℝ | a*freqScale k < |ω| ∧ |ω| < (Dk k)^(3/2-δ)}).toReal)
      (𝓝[≠] (0:ℝ)) atTop := by
  obtain ⟨A,hA,T⟩ := frequency_window hd
  apply tendsto_atTop_mono' (f₁ := fun k => ((bd d-a)/2)*exp (β*waveLog k - A*Phi (waveLog k)))
  · filter_upwards [T a ha ha', eventually_Dk_pos, window_le_power A hδ] with k h hk hw
    haveI := (swapBond d).Sk_prob hqH hq0 hq k
    have hscale := h q hqH hq0 hq
    have hm := measureReal_mono (μ := Sk q k) (show {ω : ℝ | a*freqScale k < |ω| ∧ |ω| < Transport.window A k} ⊆
        {ω : ℝ | a*freqScale k < |ω| ∧ |ω| < (Dk k)^(3/2-δ)} from fun ω h => ⟨h.1,h.2.trans_le hw⟩)
    rw [Dk_pow_exp hk, neg_neg]
    have hu := mul_le_mul_of_nonneg_left (hscale.trans hm) (exp_pos (β*waveLog k)).le
    rw [show β*waveLog k-A*Phi (waveLog k) = β*waveLog k + -(A*Phi (waveLog k)) by ring, exp_add]
    convert hu using 1 <;> simp only [neg_mul,Measure.real] at * <;> ring
  · exact ((tendsto_exp_growth hβ A).comp waveLog_tendsto).const_mul_atTop (by linarith)
end Kpz.Main
