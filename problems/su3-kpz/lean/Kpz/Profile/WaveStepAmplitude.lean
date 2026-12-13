module

public import Kpz.Profile.WaveStepSinc
public import Kpz.Profile.WaveStepDerivative

/-!
# Amplitudes after integration by parts

The leading term has a square-root denominator and an oscillatory
sine. The remaining term has an absolutely integrable derivative, so
one more integration by parts gains a full inverse power of z.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal ContDiff

namespace Kpz.Profile.Step

def amp (p : ℝ) := (1 - cos (p^(3/2:ℝ)))/p

def remAmp (p : ℝ) := (1 - cos (p^(3/2:ℝ)))/p^2

def ampDeriv (p : ℝ) := 3/2 * (p^(-(1/2):ℝ) * sin (p^(3/2:ℝ))) - remAmp p

def remDeriv (p : ℝ) := 3/2 * sinc (p^(3/2:ℝ)) - 2 * sincSquare (p^(3/2:ℝ))

variable {p R : ℝ}

lemma three_halves (hp : 0 ≤ p) : p^(3/2:ℝ) = p * √p := by
  rw [Real.sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by ring,
    Real.rpow_add_of_nonneg hp zero_le_one (by norm_num),Real.rpow_one]

lemma three_halves_sq (hp : 0 ≤ p) : (p^(3/2:ℝ))^2 = p^3 := by
  rw [three_halves hp,mul_pow,Real.sq_sqrt hp]
  ring

private lemma num_bound (hp : 0 ≤ p) : |1 - cos (p^(3/2:ℝ))| ≤ p^3/2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _)),← three_halves_sq hp]
  linarith [Real.one_sub_sq_div_two_le_cos (x := p^(3/2:ℝ))]

private lemma num_large (p : ℝ) : |1 - cos p| ≤ 2 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
  linarith [Real.neg_one_le_cos p]

lemma amp_small (hp : 0 ≤ p) : |amp p| ≤ p^2/2 := by
  rcases hp.eq_or_lt with h|h
  · simp [← h,amp]
  rw [amp,abs_div,abs_of_pos h,div_le_iff₀ h]
  exact (num_bound hp).trans_eq (by ring)

lemma remAmp_small (hp : 0 ≤ p) : |remAmp p| ≤ p/2 := by
  rcases hp.eq_or_lt with h|h
  · simp [← h,remAmp]
  rw [remAmp,abs_div,abs_of_pos (sq_pos_of_pos h),div_le_iff₀ (sq_pos_of_pos h)]
  exact (num_bound hp).trans_eq (by ring)

lemma amp_large (p : ℝ) : |amp p| ≤ 2/|p| := by
  rw [amp,abs_div]
  exact div_le_div_of_nonneg_right (num_large _) (abs_nonneg _)

lemma amp_bound (hp : 0 ≤ p) : |amp p| ≤ 2 := by
  rcases le_total p 1 with h|h
  · exact (amp_small hp).trans (by nlinarith)
  exact (amp_large p).trans (div_le_self (by norm_num) (h.trans (le_abs_self _)))

lemma remAmp_bound (hp : 0 ≤ p) : |remAmp p| ≤ 2 := by
  rcases le_total p 1 with h|h
  · exact (remAmp_small hp).trans (by linarith)
  rw [remAmp,abs_div]
  exact (div_le_self (abs_nonneg _) (by rw [abs_of_nonneg (sq_nonneg _)];nlinarith)).trans
    (num_large _)

lemma amp_tendsto : Tendsto amp atTop (𝓝 0) :=
  squeeze_zero_norm (fun p => by rw [Real.norm_eq_abs];exact amp_large p)
    (tendsto_const_nhds.div_atTop tendsto_abs_atTop_atTop)

lemma amp_continuous : ContinuousOn amp (Ici 0) := by
  intro p hp
  rcases (show 0 ≤ p from hp).eq_or_lt with h|h
  · subst p
    rw [ContinuousWithinAt,show amp 0 = 0 by simp [amp]]
    apply squeeze_zero_norm' (a := fun p : ℝ => p^2/2)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [Real.norm_eq_abs]
      exact amp_small hx
    simpa using (((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).div_const (2:ℝ) :
      Tendsto (fun x : ℝ => x^2/2) (𝓝[≥] 0) (𝓝 (0^2/2)))
  apply ContinuousAt.continuousWithinAt
  unfold amp
  fun_prop (disch := first | exact h.ne' | norm_num)

lemma remAmp_continuous : ContinuousOn remAmp (Ici 0) := by
  intro p hp
  rcases (show 0 ≤ p from hp).eq_or_lt with h|h
  · subst p
    rw [ContinuousWithinAt,show remAmp 0 = 0 by simp [remAmp]]
    apply squeeze_zero_norm' (a := fun p : ℝ => p/2)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [Real.norm_eq_abs]
      exact remAmp_small hx
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds).div_const (2:ℝ) :
      Tendsto (fun x : ℝ => x/2) (𝓝[≥] 0) (𝓝 (0/2)))
  apply ContinuousAt.continuousWithinAt
  unfold remAmp
  fun_prop (disch := first | exact pow_ne_zero _ h.ne' | norm_num)

private lemma num_deriv (hp : 0 < p) :
    HasDerivAt (fun x : ℝ => 1 - cos (x^(3/2:ℝ)))
      (sin (p^(3/2:ℝ)) * (3/2 * √p)) p := by
  have h := (Real.hasDerivAt_rpow_const (p := 3/2) (Or.inl hp.ne')).cos.const_sub 1
  simpa only [neg_mul,neg_neg,Real.sqrt_eq_rpow,show (3/2:ℝ)-1 = 1/2 by ring] using! h

lemma amp_deriv (hp : 0 < p) : HasDerivAt amp (ampDeriv p) p := by
  have h := (num_deriv hp).div (hasDerivAt_id' p) hp.ne'
  convert h using 1
  · rfl
  rw [ampDeriv,remAmp,Real.rpow_neg hp.le,← Real.sqrt_eq_rpow]
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hp.le]
  ring

lemma remAmp_deriv (hp : 0 < p) : HasDerivAt remAmp (remDeriv p) p := by
  have h := (num_deriv hp).div ((hasDerivAt_id' p).pow 2) (pow_ne_zero _ hp.ne')
  convert h using 1
  · rfl
  rw [remDeriv,Real.sinc_of_ne_zero (by positivity),sincSquare,three_halves hp.le]
  norm_num
  field_simp
  ring_nf
  simp only [Real.sq_sqrt hp.le,show √p ^ 3 = p*√p by rw [pow_succ,Real.sq_sqrt hp.le]]
  ring

lemma remDeriv_small (hp : 0 < p) : ‖remDeriv p‖ ≤ 3 := by
  have h : 0 < p^(3/2:ℝ) := by positivity
  have h₂ : |sincSquare (p^(3/2:ℝ))| ≤ 1/2 := by
    rw [sincSquare,abs_div,abs_of_pos (sq_pos_of_pos h),div_le_iff₀ (sq_pos_of_pos h),
      three_halves_sq hp.le]
    exact (num_bound hp.le).trans_eq (by ring)
  rw [remDeriv,Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2),abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_sinc_le_one (p^(3/2:ℝ))]

lemma remDeriv_large (hp : 1 ≤ p) : ‖remDeriv p‖ ≤ 6 * p^(-(3/2):ℝ) := by
  have hp' := zero_lt_one.trans_le hp
  have h : 1 ≤ p^(3/2:ℝ) := Real.one_le_rpow hp (by norm_num)
  have h' := zero_lt_one.trans_le h
  have h₂ : |sincSquare (p^(3/2:ℝ))| ≤ 2/(p^(3/2:ℝ)) := by
    rw [sincSquare,abs_div,abs_of_pos (sq_pos_of_pos h')]
    exact (div_le_div_of_nonneg_right (num_large _) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by norm_num) h' (by nlinarith))
  have h₁ : |sinc (p^(3/2:ℝ))| ≤ 1/(p^(3/2:ℝ)) := by
    rw [Real.sinc_of_ne_zero h'.ne',abs_div,abs_of_pos h']
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) h'.le
  rw [remDeriv,Real.norm_eq_abs,Real.rpow_neg hp'.le]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2),abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [div_eq_mul_inv 2] at h₂
  rw [div_eq_mul_inv 1] at h₁
  linarith [inv_nonneg.mpr h'.le]

theorem remDeriv_integral : IntegrableOn remDeriv (Ioi 0) ∧
    (∫ p in Ioi (0:ℝ), ‖remDeriv p‖) ≤ 15 := by
  have hm : Measurable remDeriv := by
    have hs := Real.continuous_sinc.measurable
    unfold remDeriv sincSquare
    fun_prop
  have h₁ : IntegrableOn (fun _ : ℝ => (3:ℝ)) (Ioc 0 1) := integrableOn_const (by simp)
  have h₂ := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ)< -1)
    (show (0:ℝ)<1 by norm_num)).const_mul 6
  have he : ∀ᵐ p ∂volume.restrict (Ioc (0:ℝ) 1), ‖remDeriv p‖ ≤ 3 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hx => remDeriv_small hx.1
  have hf : ∀ᵐ p ∂volume.restrict (Ioi (1:ℝ)), ‖remDeriv p‖ ≤ 6 * p^(-(3/2):ℝ) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hx => remDeriv_large (mem_Ioi.mp hx).le
  have hi : IntegrableOn remDeriv (Ioc 0 1) := h₁.mono' hm.aestronglyMeasurable he
  have hj : IntegrableOn remDeriv (Ioi 1) := h₂.mono' hm.aestronglyMeasurable hf
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ)≤1)]
  refine ⟨hi.union hj,?_⟩
  rw [setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi.norm hj.norm]
  refine (add_le_add (integral_mono_ae hi.norm h₁ he) (integral_mono_ae hj.norm h₂ hf)).trans ?_
  rw [setIntegral_const,volume_real_Ioc,smul_eq_mul,integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  norm_num

lemma ampDeriv_integrable (hR : 0 ≤ R) : IntervalIntegrable ampDeriv volume 0 R := by
  have hh : Continuous (fun p : ℝ => sin (p^(3/2:ℝ))) := by fun_prop (disch := norm_num)
  have hi := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := R)
    (by norm_num : (-1:ℝ)< -(1/2))).mul_continuousOn hh.continuousOn
  have hj : IntervalIntegrable remAmp volume 0 R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hR]
    exact remAmp_continuous.mono Icc_subset_Ici_self
  exact (hi.const_mul _).sub hj

end Kpz.Profile.Step
