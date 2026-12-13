module

public import Quench.Response.Pulse
public import Mathlib.Analysis.Fourier.Inversion

/-!
# Uniqueness from Laplace data on positive times

We will compare two formulas for a time primitive. Exponential integrability of each
formula suffices. Equality of the real Laplace transforms extends to a complex
half-plane, where Fourier inversion recovers the functions at all positive times.
-/

@[expose] public section
noncomputable section

open Filter Set MeasureTheory Topology Complex
open scoped FourierTransform

namespace Quench

def decay (r t : ℝ) := Real.exp (-r * t)

def timeLaplace (f : ℝ → ℂ) (r : ℝ) := ∫ t in Ioi (0 : ℝ), (decay r t : ℂ) * f t

def ExponentialOrder (f : ℝ → ℂ) : Prop :=
  ∀ r : ℝ, 0 < r → IntegrableOn (fun t => (decay r t : ℂ) * f t) (Ioi 0) volume

def complexTime (f : ℝ → ℂ) (z : ℂ) :=
  ∫ t in Ioi (0 : ℝ), exp (-z * ↑(max t 0)) * f t

variable {f g : ℝ → ℂ}

theorem decay_pos (r t : ℝ) : 0 < decay r t := Real.exp_pos _

theorem decay_integrable {r : ℝ} (hr : 0 < r) (a : ℝ) :
    IntegrableOn (decay r) (Ioi a) volume :=
  integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) a

theorem decay_integral {r : ℝ} (hr : 0 < r) (a : ℝ) :
    ∫ t in Ioi a, decay r t = decay r a / r := by
  unfold decay
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hr)]
  simp

theorem complexTime_real (f : ℝ → ℂ) (r : ℝ) : complexTime f r = timeLaplace f r := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [max_eq_left (le_of_lt ht), decay, ofReal_exp, ofReal_mul, ofReal_neg]

theorem complexTime_analytic (hc : ContinuousOn f (Ioi 0)) (hi : ExponentialOrder f)
    (z : ℂ) (hz : 0 < z.re) : AnalyticAt ℂ (complexTime f) z := by
  let r := z.re / 2
  let B := fun t : ℝ => ‖exp (-(r : ℂ) * ↑(max t 0)) * f t‖
  have hB : IntegrableOn B (Ioi 0) volume := by
    refine (Integrable.norm (hi r (half_pos hz))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [B, max_eq_left (le_of_lt ht), decay, ofReal_exp, ofReal_mul, ofReal_neg]
  refine analytic_integral (F := fun (w : ℂ) (t : ℝ) => exp (-w * ↑(max t 0)) * f t)
    ?_ hB ?_
  · intro w
    exact (Continuous.aestronglyMeasurable (by fun_prop :
        Continuous (fun t : ℝ => exp (-w * ↑(max t 0))))).mul
      (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [(continuous_re.tendsto z).eventually (lt_mem_nhds (half_lt_self hz))] with w hw
  intro t
  refine ⟨by fun_prop, ?_⟩
  simp only [B, norm_mul, norm_exp, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  gcongr

def extendedTime (f : ℝ → ℂ) := (Ioi 0).indicator (fun t => (decay 1 t : ℂ) * f t)

theorem extendedTime_integrable (hi : ExponentialOrder f) :
    Integrable (extendedTime f) volume :=
  (integrable_indicator_iff measurableSet_Ioi).mpr (hi 1 one_pos)

theorem extendedTime_continuousAt (hc : ContinuousOn f (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (extendedTime f) t := by
  have h : ContinuousAt (fun t => (decay 1 t : ℂ) * f t) t :=
    (by unfold decay; fun_prop : ContinuousAt (fun t => (decay 1 t : ℂ)) t).mul
      (hc.continuousAt (Ioi_mem_nhds ht))
  exact h.congr (show (fun t => (decay 1 t : ℂ) * f t) =ᶠ[𝓝 t] extendedTime f by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact (indicator_of_mem hy (fun t => (decay 1 t : ℂ) * f t)).symm)

theorem fourier_extendedTime (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (extendedTime f) ξ = complexTime f (1 + ↑(2*Real.pi*ξ) * I) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let G := fun t : ℝ => exp (↑(-2*Real.pi*t*ξ) * I) * ((decay 1 t : ℂ) * f t)
  have he : (fun t : ℝ => exp (↑(-2*Real.pi*t*ξ) * I) • extendedTime f t) =
      (Ioi (0:ℝ)).indicator G :=
    funext fun t => (indicator_mul_right (i := t) (Ioi 0)
      (fun t => exp (↑(-2*Real.pi*t*ξ) * I)) (fun t => (decay 1 t : ℂ) * f t)).symm
  rw [he, integral_indicator measurableSet_Ioi, complexTime]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only [G, decay]
  rw [max_eq_left (le_of_lt ht), ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  push_cast
  congr 2
  ring

/-- Equality at positive real rates gives pointwise equality at positive times.
There is no regularity requirement at the origin. -/
theorem timeLaplace_ext (hc : ContinuousOn f (Ioi 0)) (hd : ContinuousOn g (Ioi 0))
    (hi : ExponentialOrder f) (hj : ExponentialOrder g)
    (he : ∀ r : ℝ, 0 < r → timeLaplace f r = timeLaplace g r) : EqOn f g (Ioi 0) := by
  have ha := analytic_eq_right (complexTime_analytic hc hi) (complexTime_analytic hd hj)
    (fun r hr => by rw [complexTime_real, complexTime_real, he r hr])
  have hf := extendedTime_integrable hi
  have hg := extendedTime_integrable hj
  have hzero : 𝓕 (extendedTime f - extendedTime g) = 0 := by
    ext1 ξ
    let p := fun t : ℝ => exp (↑(-2*Real.pi*t*ξ) * I)
    have hp {u : ℝ → ℂ} (hu : Integrable u volume) :
        Integrable (fun t => p t * u t) volume :=
      hu.bdd_mul (by unfold p; fun_prop) (ae_of_all _ fun t => (norm_exp_ofReal_mul_I _).le)
    have heq : 𝓕 (extendedTime f) ξ = 𝓕 (extendedTime g) ξ := by
      rw [fourier_extendedTime, fourier_extendedTime, ha _ (by simp)]
    rw [Real.fourier_real_eq_integral_exp_smul, Pi.zero_apply]
    simp only [smul_eq_mul, Pi.sub_apply, mul_sub]
    rw [integral_sub (hp hf) (hp hg), sub_eq_zero]
    simpa only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul] using heq
  intro t ht
  have h := (hf.sub hg).fourierInv_fourier_eq (by rw [hzero]; exact integrable_zero _ _ _)
    ((extendedTime_continuousAt hc ht).sub (extendedTime_continuousAt hd ht))
  have hf0 : 𝓕⁻ (0 : ℝ → ℂ) t = 0 := by
    simp [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  rw [hzero, hf0, Pi.sub_apply, extendedTime,
    extendedTime, indicator_of_mem ht, indicator_of_mem ht, eq_comm, sub_eq_zero] at h
  exact mul_left_cancel₀ (ofReal_ne_zero.mpr (decay_pos 1 t).ne') h

def primitive (f : ℝ → ℂ) (s : ℝ) := ∫ t in (0:ℝ)..s, f t

/-- Exchanging the two time integrals. The bound is one-dimensional and can be
used for either a finite pulse or an exponential filter. -/
theorem primitive_swap {h : ℝ → ℂ} (hm : Measurable h) (hf : Measurable f)
    (hi : IntegrableOn h (Ioi 0) volume)
    (hb : IntegrableOn (fun t => ‖f t‖ * ∫ s in Ioi t, ‖h s‖) (Ioi 0) volume) :
    IntegrableOn (fun s => h s * primitive f s) (Ioi 0) volume ∧
    (∫ s in Ioi 0, h s * primitive f s) = ∫ t in Ioi 0, f t * ∫ s in Ioi t, h s := by
  let F := fun p : ℝ × ℝ => if p.2 < p.1 then h p.1 * f p.2 else 0
  let ν := volume.restrict (Ioi (0 : ℝ))
  have mF : Measurable F := Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
    ((hm.comp measurable_fst).mul (hf.comp measurable_snd)) measurable_const
  have hL (s : ℝ) (hs : 0 < s) : ∫ t, F (s,t) ∂ν = h s * primitive f s := by
    have eq : (fun t => F (s,t)) = (Iio s).indicator (fun t => h s * f t) := rfl
    unfold ν
    rw [eq, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, integral_const_mul, primitive, intervalIntegral.integral_of_le hs.le,
      integral_Ioc_eq_integral_Ioo]
  have hR (t : ℝ) : (fun s => F (s,t)) = (Ioi t).indicator (fun s => f t * h s) := by
    ext1 s
    simp only [F, indicator, mem_Ioi, mul_comm (f t)]
  have hF : Integrable F (ν.prod ν) := by
    apply (integrable_prod_iff' mF.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hR]
      exact (Integrable.const_mul hi (f t)).indicator measurableSet_Ioi
    · refine Integrable.congr hb ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have e := congrArg (fun G : ℝ → ℂ => ∫ s, ‖G s‖ ∂ν) (hR t)
      rw [e]
      simp only [norm_indicator_eq_indicator_norm, norm_mul]
      unfold ν
      rw [integral_indicator measurableSet_Ioi,
        Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (le_of_lt ht)), integral_const_mul]
  have h₁ : (fun s => ∫ t, F (s,t) ∂ν) =ᵐ[ν] (fun s => h s * primitive f s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hL _ hs
  refine ⟨hF.integral_prod_left.congr h₁, ?_⟩
  rw [← integral_congr_ae h₁, ← integral_prod _ hF, integral_prod_symm _ hF]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  unfold ν
  rw [hR, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi (le_of_lt ht)), integral_const_mul]

theorem primitive_decay (hm : Measurable f) {r : ℝ} (hr : 0 < r)
    (hi : IntegrableOn (fun t => (decay r t : ℂ) * f t) (Ioi 0) volume) :
    IntegrableOn (fun t => (decay r t : ℂ) * primitive f t) (Ioi 0) volume ∧
    timeLaplace (primitive f) r = (r : ℂ)⁻¹ * timeLaplace f r := by
  have hb : IntegrableOn (fun t => ‖f t‖ * ∫ s in Ioi t, ‖(decay r s : ℂ)‖) (Ioi 0) volume := by
    refine ((Integrable.norm hi).div_const r).congr (ae_of_all _ fun t => ?_)
    simp only [norm_mul, Complex.norm_of_nonneg (decay_pos _ _).le, decay_integral hr]
    ring
  have h := primitive_swap (h := fun t => (decay r t : ℂ)) (by unfold decay; fun_prop)
    hm (Integrable.ofReal (decay_integrable hr 0)) hb
  refine ⟨h.1, h.2.trans ?_⟩
  rw [timeLaplace, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  rw [integral_complex_ofReal, decay_integral hr, ofReal_div]
  ring

theorem ExponentialOrder.primitiveOrder (hi : ExponentialOrder f) (hm : Measurable f) :
    ExponentialOrder (primitive f) :=
  fun _ hr => (primitive_decay hm hr (hi _ hr)).1

theorem ExponentialOrder.integrableOn (hi : ExponentialOrder f) (hm : Measurable f)
    {s : ℝ} : IntegrableOn f (Ioo 0 s) volume := by
  have h := (hi 1 one_pos).mono_set (show Ioo 0 s ⊆ Ioi (0:ℝ) from Ioo_subset_Ioi_self)
  refine (Integrable.const_mul h (Real.exp s : ℂ)).norm.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  simp only [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, decay, ← Real.exp_add]
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr (by linarith [ht.2]))

theorem ExponentialOrder.primitive_continuous (hi : ExponentialOrder f) (hm : Measurable f) :
    ContinuousOn (primitive f) (Ioi 0) := by
  intro t ht
  have hp : 0 < t := ht
  have hc : IntegrableOn f (uIcc 0 (t+1)) volume := by
    rw [uIcc_of_le (by positivity), integrableOn_Icc_iff_integrableOn_Ioo]
    exact hi.integrableOn hm
  exact ((intervalIntegral.continuousOn_primitive_interval hc).continuousAt
    (by rw [uIcc_of_le (by positivity)]; exact Icc_mem_nhds hp (by linarith))).continuousWithinAt

end Quench
end
