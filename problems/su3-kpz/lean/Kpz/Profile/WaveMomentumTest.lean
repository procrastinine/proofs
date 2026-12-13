module

public import Kpz.Profile.WaveMomentumPacket
public import Kpz.Profile.WaveUniformShape
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Testing a proposed scaling profile at a single time

A prediction for the spatial cosine transform determines the phase
averaged at fixed momentum. To identify this conditional average we
only need the initial momentum distribution and the correlations of
the unit-time packet with all of its spatial translates.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Clock

variable {Ω : Type*} [MeasurableSpace Ω] {M : ℝ → ℝ → ℝ} {P : Packet Ω}
  {a C : ℝ} {w : ℝ → ℝ}

lemma packet_quadratic (C : ℝ) : Integrable (fun k => 1+C*k^2) packetMeasure := by
  suffices hi : Integrable (fun k : ℝ => k^2) packetMeasure from
    (integrable_const _).add (hi.const_mul C)
  have hm : Measurable (fun k => ENNReal.ofReal (packetDensity k)) := by
    unfold packetDensity
    fun_prop
  rw [packetMeasure,integrable_withDensity_iff_integrable_smul' hm (by simp)]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (packetDensity_pos _).le]
  have hi : IntegrableOn (fun k : ℝ => k^2 * exp (-k)) (Ioi 0) := by
    simpa only [Real.rpow_two,Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_rpow (by norm_num : (-1:ℝ)<2) zero_lt_one
  have h : IntegrableOn (fun k : ℝ => packetDensity k * k^2) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hi.div_const 2) (fun k hk => ?_) measurableSet_Ioi
    simp only [packetDensity,abs_of_pos (mem_Ioi.mp hk)]
    ring
  have h' : IntegrableOn (fun k : ℝ => packetDensity k * k^2) (Iic 0) := by
    apply (integrableOn_Iic_iff_integrableOn_Iio).mpr
    simpa only [packetDensity,neg_sq,abs_neg,neg_Ioi,neg_zero] using h.comp_neg
  simpa using h'.union h

lemma cosine_measurable (hw : Shape w) : Measurable (cosine w) := by
  have hm : Measurable (fun z : ℝ × ℝ => cos (z.1*z.2)*w z.2) :=
    (measurable_fst.mul measurable_snd).cos.mul (hw.continuous.measurable.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma cosine_abs (hw : Shape w) (hn : ∀ y, 0 ≤ w y) (p : ℝ) : |cosine w p| ≤ 1 := by
  rw [cosine,← Real.norm_eq_abs,← hw.mass]
  refine norm_integral_le_of_norm_le hw.integrable (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn y)]
  exact mul_le_of_le_one_left (hn y) (abs_cos_le_one _)

namespace Packet

/-- M N k denotes the microscopic cosine transform at momentum k/N²
and time N³. Only one time enters the packet test. -/
structure OneTime (P : Packet Ω) (M : ℝ → ℝ → ℝ) : Prop where
  momentum : (P.law : Measure Ω).map (P.p 0) = packetMeasure.map (fun k => -k)
  tested : ∀ s, Tendsto (fun N : ℝ => ∫ k, phase (s*(-k)) * (M N k:ℂ) ∂packetMeasure) atTop
    (𝓝 (∫ y, phase (s*P.p 0 y + P.ω y) ∂(P.law : Measure Ω)))

theorem OneTime.test_response {R : ℝ → ℝ} (h : P.OneTime M)
    (hm : ∀ᶠ N in atTop, Measurable (M N))
    (hb : ∀ᶠ N in atTop, ∀ k, |M N k| ≤ 1+C*k^2)
    (hr : Measurable R) (he : ∀ᵐ k ∂packetMeasure,
      Tendsto (fun N => M N k) atTop (𝓝 (R k))) (s : ℝ) :
    (∫ y, phase (s*P.p 0 y) * phase (P.ω y) ∂(P.law : Measure Ω)) =
      ∫ y, phase (s*P.p 0 y) * (R (-P.p 0 y):ℂ) ∂(P.law : Measure Ω) := by
  let f := fun k : ℝ => phase (s*k)*(R (-k) : ℂ)
  have hf : Measurable f :=
    (show Measurable fun k : ℝ => phase (s*k) by unfold phase; fun_prop).mul
      (hr.comp measurable_neg).complex_ofReal
  have hs : Tendsto (fun N : ℝ => ∫ k, phase (s*(-k)) * (M N k:ℂ) ∂packetMeasure) atTop
      (𝓝 (∫ k, f (-k) ∂packetMeasure)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun k => 1+C*k^2)
      ?_ ?_ (packet_quadratic C) ?_
    · filter_upwards [hm] with N hN
      exact ((show Measurable fun k : ℝ => phase (s*(-k)) by unfold phase; fun_prop).mul
        hN.complex_ofReal).aestronglyMeasurable
    · filter_upwards [hb] with N hN
      refine .of_forall fun k => ?_
      rw [norm_mul,phase,Complex.norm_exp_I_mul_ofReal,one_mul,Complex.norm_real,Real.norm_eq_abs]
      exact hN k
    filter_upwards [he] with k hk
    simp only [f,neg_neg]
    exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hk)
  have h₁ := tendsto_nhds_unique (h.tested s) hs
  have h₂ := integral_map (μ := (P.law : Measure Ω)) (P.momentum 0).aemeasurable
    hf.aestronglyMeasurable
  rw [h.momentum,integral_map (show Measurable fun k : ℝ => -k by fun_prop).aemeasurable
    hf.aestronglyMeasurable] at h₂
  refine (integral_congr_ae ?_).trans (h₁.trans h₂)
  filter_upwards with y
  simp only [phase,Complex.ofReal_add,mul_add,Complex.exp_add]

theorem OneTime.test (h : P.OneTime M)
    (hm : ∀ᶠ N in atTop, Measurable (M N))
    (hb : ∀ᶠ N in atTop, ∀ k, |M N k| ≤ 1+C*k^2)
    (hw : Shape w) (he : ∀ᵐ k ∂packetMeasure,
      Tendsto (fun N => M N k) atTop (𝓝 (cosine w (a*k)))) (s : ℝ) :
    (∫ y, phase (s*P.p 0 y) * phase (P.ω y) ∂(P.law : Measure Ω)) =
      ∫ y, phase (s*P.p 0 y) * (cosine w (a*P.p 0 y):ℂ) ∂(P.law : Measure Ω) := by
  have ht := h.test_response (R := fun k => cosine w (a*k)) hm hb
    ((cosine_measurable hw).comp (measurable_id.const_mul a)) he s
  simpa only [mul_neg,cosine_even w _] using ht

end Packet

end Kpz.Profile.UniformColour.Certificate.Clock
