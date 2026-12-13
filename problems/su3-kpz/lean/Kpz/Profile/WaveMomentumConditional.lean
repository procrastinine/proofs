module

public import Kpz.Profile.WaveMomentumBand
public import Kpz.Profile.WaveMomentumSigned

/-!
# Conditioning the real time response on the packet momentum

Since the microscopic transform is real, conjugating the test at the
opposite spatial translate gives the same limit. Thus the sine of the
limiting frequency integrates to zero conditionally on the momentum.
The cosine can be tested against every integrable momentum function.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ENNReal ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Clock.Packet.OneTime

variable {Ω : Type*} [MeasurableSpace Ω] {P : Packet Ω} {M : ℝ → ℝ → ℝ}

private def translated (P : Packet Ω) (s : ℝ) (Z : Ω → ℂ) :=
  ∫ y, phase (s*P.p 0 y)*Z y ∂(P.law : Measure Ω)

private lemma translated_momentum (ht : P.OneTime M)
    (hm : ∀ᶠ N in atTop, Measurable (M N)) (s : ℝ) :
    Tendsto (fun N => translated P s (fun y => (M N (-P.p 0 y):ℂ))) atTop
      (𝓝 (translated P s (fun y => phase (P.ω y)))) := by
  have h := ht.tested s
  simp only [phase,Complex.ofReal_add,mul_add,Complex.exp_add] at h
  refine h.congr' ?_
  filter_upwards [hm] with N hN
  let f := fun k : ℝ => phase (s*k)*(M N (-k) : ℂ)
  have hf : Measurable f := by unfold f phase; fun_prop
  have he := integral_map (μ := (P.law : Measure Ω)) (P.momentum 0).aemeasurable
    hf.aestronglyMeasurable
  rw [ht.momentum,integral_map (show Measurable fun k : ℝ => -k by fun_prop).aemeasurable
    hf.aestronglyMeasurable] at he
  simpa only [translated,f,neg_neg,phase] using he

private lemma reverse (P : Packet Ω) (Z : Ω → ℂ) (s : ℝ) :
    conj (translated P (-s) Z) = translated P s (fun y => conj (Z y)) := by
  rw [translated,translated,← integral_conj]
  apply integral_congr_ae
  filter_upwards with y
  simp only [neg_mul,phase,map_mul,← Complex.exp_conj,Complex.ofReal_neg,map_neg,
    Complex.conj_I,Complex.conj_ofReal,mul_neg,neg_neg]

private lemma reflected (ht : P.OneTime M)
    (hm : ∀ᶠ N in atTop, Measurable (M N)) (s : ℝ) :
    translated P s (fun y => phase (P.ω y)) =
      translated P s (fun y => conj (phase (P.ω y))) := by
  have hs := Complex.continuous_conj.continuousAt.tendsto.comp (ht.translated_momentum hm (-s))
  simp only [Function.comp_def,reverse,Complex.conj_ofReal] at hs
  exact tendsto_nhds_unique (ht.translated_momentum hm s) hs

theorem real_test (ht : P.OneTime M) (hm : ∀ᶠ N in atTop, Measurable (M N)) (s : ℝ) :
    (∫ y, phase (s*P.p 0 y)*phase (P.ω y) ∂(P.law : Measure Ω)) =
      ∫ y, phase (s*P.p 0 y)*(cos (P.ω y):ℂ) ∂(P.law : Measure Ω) := by
  have hp := P.momentum 0
  have hv := P.frequency
  have hi : Integrable (fun y => phase (s*P.p 0 y)*phase (P.ω y)) (P.law : Measure Ω) := by
    refine (integrable_const (1:ℝ)).mono' (by unfold phase; fun_prop) (.of_forall fun y => ?_)
    rw [norm_mul,phase,phase,Complex.norm_exp_I_mul_ofReal,Complex.norm_exp_I_mul_ofReal,mul_one]
  have hj : Integrable (fun y => phase (s*P.p 0 y)*conj (phase (P.ω y)))
      (P.law : Measure Ω) := by
    refine (integrable_const (1:ℝ)).mono' (by unfold phase; fun_prop) (.of_forall fun y => ?_)
    rw [norm_mul,Complex.norm_conj,phase,phase,Complex.norm_exp_I_mul_ofReal,
      Complex.norm_exp_I_mul_ofReal,mul_one]
  have hu := ht.reflected hm s
  unfold translated at hu
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [two_mul]
  conv_lhs => rhs; rw [hu]
  rw [← integral_add hi hj,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [← mul_add,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat,
    show (phase (P.ω y)).re = cos (P.ω y) by
      rw [phase,mul_comm,Complex.exp_ofReal_mul_I_re]]
  ring

theorem test_integrable (ht : P.OneTime M)
    (hm : ∀ᶠ N in atTop, Measurable (M N)) (hb : ∀ᶠ N in atTop, ∀ k, |M N k| ≤ 1)
    {f : ℝ → ℝ} (hF : Measurable f)
    (hi : Integrable (fun y => f (P.p 0 y)) (P.law : Measure Ω)) :
    Tendsto (fun N => ∫ y, M N (-P.p 0 y) * f (P.p 0 y) ∂(P.law : Measure Ω)) atTop
      (𝓝 (∫ y, cos (P.ω y) * f (P.p 0 y) ∂(P.law : Measure Ω))) := by
  refine Weak.integrable_test (p:=P.p 0) (a:=fun y => cos (P.ω y))
    (A:=fun N y => M N (-P.p 0 y)) (P.momentum 0) P.frequency.cos
    (fun _ => abs_cos_le_one _) ?_ ?_ hF hi
  · filter_upwards [hm,hb] with N hN hN'
    exact ⟨hN.comp (P.momentum 0).neg,fun _ => hN' _⟩
  intro s
  rw [← ht.real_test hm]
  exact ht.translated_momentum hm s

end Kpz.Profile.UniformColour.Certificate.Clock.Packet.OneTime
