import Kpz.Profile.WaveMomentumSingle

/-!
# Integrability at the limiting time coordinate

The quantitative differentiation estimate controls a truncated error in
mean. Markov's inequality gives convergence in measure, which recovers
measurability at time zero. This also supplies the missing finite second
moment by comparison with a fixed positive difference quotient.
-/

noncomputable section

open Real Set Filter Metric MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Clock

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {d h A ε : ℝ}

lemma Controls.measure (H : Controls D h A) (hh : 0 < h) (he : 0 < ε) :
    D.ν {y | ε ≤ dist (D.slope h y) (D.ω y)} ≤
      ENNReal.ofReal A / ENNReal.ofReal (min 1 ε) := by
  obtain ⟨E,hi,hb,hu⟩ := H
  have he' := (ENNReal.ofReal_pos.mpr (lt_min zero_lt_one he)).ne'
  have hn : 0 ≤ᵐ[D.ν] E := hb.mono fun y hy =>
    (le_min zero_le_one (abs_nonneg _)).trans (hy h hh le_rfl)
  refine (measure_mono_ae ?_).trans ((meas_ge_le_lintegral_div
    hi.aemeasurable.ennreal_ofReal he' ENNReal.ofReal_ne_top).trans ?_)
  · filter_upwards [hb] with y hy hy'
    change ε ≤ dist _ _ at hy'
    rw [Real.dist_eq] at hy'
    exact ENNReal.ofReal_le_ofReal ((min_le_min_left _ hy').trans (hy h hh le_rfl))
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hu) _

private lemma error_vanish (hd : 0 < d) :
    Tendsto (fun h => 10^9*√(d*h)*log (2*d/h)^3) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun h : ℝ => 2*d/h) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity : 0 < 2*d)
  have h := ((isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp
    ht).const_mul (10^9*√(2*d^2))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : 0 < a := ha
  simp only [Function.comp_apply,show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast,
    ← Real.sqrt_eq_rpow]
  rw [show d*a = 2*d^2/(2*d/a) by field_simp, Real.sqrt_div (x := 2*d^2) (by positivity)]
  ring

theorem Data.slope_in_measure (H : Data D d) (hd : 2 ≤ d) :
    TendstoInMeasure D.ν D.slope (𝓝[>] 0) D.ω := by
  have hd' : 0 < d := by linarith only [hd]
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have ht := ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal (error_vanish hd'))
    (Or.inr (ENNReal.ofReal_pos.mpr (lt_min zero_lt_one hε)).ne')
  rw [ENNReal.ofReal_zero,ENNReal.zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (by positivity : 0 < 1/(10^16*d)))] with h hh hu
  exact (H.derivative hd hh hu.le).measure hh hε

lemma Data.omega_measurable (H : Data D d) (hd : 2 ≤ d) (hm : ∀ t, Measurable (D.p t)) :
    AEMeasurable D.ω D.ν := by
  refine (H.slope_in_measure hd).aemeasurable fun t => ?_
  exact ((hm t).sub (hm 0) |>.div_const t).aemeasurable

theorem Data.cut_finite (H : Data D d) (hd : 2 ≤ d) (hm : ∀ t, Measurable (D.p t))
    (hs : ScaleLaw D) (hc : UnitCost D) : D.Finite := by
  have hd' : 0 < d := by linarith only [hd]
  let h := 1/(10^16*d)
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨E,hi,he,_⟩ := H.derivative hd hh (le_refl h)
  have hm' : AEMeasurable (D.shifted h-D.velocity) D.ν := by
    have hf : Continuous phase := by unfold phase; fun_prop
    exact (hf.measurable.comp ((hm h).sub (hm 0) |>.div_const h)).aemeasurable.sub
      (hf.measurable.comp_aemeasurable (H.omega_measurable hd hm))
  have hl : MemLp (D.shifted h-D.velocity) 2 D.ν := by
    refine (memLp_two_iff_integrable_sq_norm hm'.aestronglyMeasurable).mpr ?_
    refine (hi.const_mul 4).mono' (hm'.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [he] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact (phase_bound _ _).trans (mul_le_mul_of_nonneg_left (hy h hh le_rfl) (by norm_num))
  refine ⟨fun x => ?_,fun t _ _ x => shifted_memLp hm hs hc t x⟩
  simpa only [sub_add_sub_cancel] using (shifted_memLp hm hs hc h x).add hl

end Kpz.Profile.UniformColour.Certificate.Clock
