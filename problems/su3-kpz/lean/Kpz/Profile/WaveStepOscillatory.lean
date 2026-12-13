module

public import Kpz.Profile.WaveStepAmplitude
public import Kpz.Profile.WaveStepStationary
public import Kpz.Profile.WaveStepKernel

/-!
# Uniform bounds and spatial decay of the step kernel

One integration by parts separates an endpoint term, an oscillatory
term with a possible stationary point, and a remainder. The endpoint
term is bounded for all truncations and vanishes when the truncation
is removed. A second integration by parts controls the remainder.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal ContDiff

namespace Kpz.Profile.Step

variable {z R : ℝ}

lemma remAmp_integrable (hR : 0 ≤ R) (z : ℝ) :
    IntervalIntegrable (fun p => remAmp p * cos (z*p)) volume 0 R := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hR]
  exact (remAmp_continuous.mono Icc_subset_Ici_self).mul (by fun_prop)

private lemma remAmp_estimate (hR : 0 ≤ R) (hz : 0 < z) :
    |∫ p in (0:ℝ)..R, remAmp p * cos (z*p)| ≤ 17/z := by
  have hc : ContinuousOn remAmp (uIcc 0 R) := by
    rw [uIcc_of_le hR]
    exact remAmp_continuous.mono Icc_subset_Ici_self
  have hd (p : ℝ) (hp : p ∈ Ioo (min 0 R) (max 0 R)) : HasDerivAt remAmp (remDeriv p) p := by
    rw [min_eq_left hR] at hp
    exact remAmp_deriv hp.1
  have hv (p : ℝ) (_ : p ∈ Ioo (min 0 R) (max 0 R)) :
      HasDerivAt (fun p => sin (z*p)) (z*cos (z*p)) p := by
    simpa only [mul_one,mul_comm] using! ((hasDerivAt_id' p).const_mul z).sin
  have hi : IntegrableOn remDeriv (Ioc 0 R) := remDeriv_integral.1.mono_set Ioc_subset_Ioi_self
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr hi
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hc
    (by fun_prop : ContinuousOn (fun p => sin (z*p)) (uIcc 0 R)) hd
    (v' := fun p => z * cos (z*p)) hv hi'
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hle : |∫ p in (0:ℝ)..R, remDeriv p * sin (z*p)| ≤ 15 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le hR (.of_forall fun p _ => ?_)
      hi'.norm).trans ?_
    · rw [norm_mul,Real.norm_eq_abs (sin _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)
    rw [intervalIntegral.integral_of_le hR]
    exact (setIntegral_mono_set (s := Ioc (0:ℝ) R) remDeriv_integral.1.norm (.of_forall fun _ => norm_nonneg _)
      (.of_forall fun _ hx => hx.1)).trans remDeriv_integral.2
  have h₀ : |remAmp R * sin (z*R)| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (remAmp_bound hR)
  simp only [mul_left_comm (remAmp _) z,intervalIntegral.integral_const_mul,mul_zero,sin_zero,
    sub_zero] at he
  rw [le_div_iff₀ hz,mul_comm,← abs_of_pos hz,← abs_mul]
  rw [abs_of_pos hz,he]
  exact (abs_sub _ _).trans (by linarith)

private lemma derivative_product (z p : ℝ) :
    ampDeriv p * cos (z*p) =
      3/4 * (oscillatory (1/2) z p + oscillatory (1/2) (-z) p) - remAmp p * cos (z*p) := by
  unfold ampDeriv oscillatory phase
  rw [neg_mul,← sub_eq_add_neg,Real.sin_add,Real.sin_sub]
  ring

lemma derivative_estimate_large (hR : 0 ≤ R) (hz : 4 ≤ z) :
    |∫ p in (0:ℝ)..R, ampDeriv p * cos (z*p)| ≤ 107 / √z := by
  have hz' : 0 < z := by linarith
  have hi := oscillatory_half_integrable z 0 R
  have hj := oscillatory_half_integrable (-z) 0 R
  simp_rw [derivative_product]
  rw [intervalIntegral.integral_sub ((hi.add hj).const_mul (3/4)) (remAmp_integrable hR z),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_add hi hj]
  have h₁ := stationary_bound hz (abs_of_pos hz') hR
  have h₂ := stationary_bound hz (w := -z) (by rw [abs_neg,abs_of_pos hz']) hR
  have h₃ := (remAmp_estimate hR hz').trans (div_le_div_of_nonneg_left
    (by norm_num : (0:ℝ)≤17) (Real.sqrt_pos.mpr hz')
      ((Real.sqrt_le_left hz'.le).mpr (by nlinarith)))
  refine (abs_sub _ _).trans (le_trans (add_le_add le_rfl h₃) ?_)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/4)]
  exact (add_le_add (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    (by norm_num : (0:ℝ) ≤ 3/4)) le_rfl).trans_eq (by ring)

lemma partial_identity (hR : 0 ≤ R) (z : ℝ) :
    z * kernelPartial R z =
      -(amp R * cos (z*R)) + ∫ p in (0:ℝ)..R, ampDeriv p * cos (z*p) := by
  have hc : ContinuousOn amp (uIcc 0 R) := by
    rw [uIcc_of_le hR]
    exact amp_continuous.mono Icc_subset_Ici_self
  have hd (p : ℝ) (hp : p ∈ Ioo (min 0 R) (max 0 R)) : HasDerivAt amp (ampDeriv p) p := by
    rw [min_eq_left hR] at hp
    exact amp_deriv hp.1
  have hv (p : ℝ) (_ : p ∈ Ioo (min 0 R) (max 0 R)) :
      HasDerivAt (fun p => -cos (z*p)) (z*sin (z*p)) p := by
    simpa only [mul_one,neg_mul,mul_neg,neg_neg,mul_comm] using! ((hasDerivAt_id' p).const_mul z).cos.neg
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hc
    (by fun_prop : ContinuousOn (fun p => -cos (z*p)) (uIcc 0 R)) hd
    (v' := fun p => z * sin (z*p)) hv (ampDeriv_integrable hR)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have h₁ : amp 0 = 0 := by simp [amp]
  simp only [mul_neg,h₁,zero_mul,neg_zero,sub_zero,intervalIntegral.integral_neg,sub_neg_eq_add] at he
  rw [← he,kernelPartial,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [show ∀ᵐ p : ℝ, p ≠ 0 by simp [ae_iff]] with p hp
  intro _
  rw [carrier_eq z hp,amp]
  ring

lemma kernelPartial_large (hz : 4 ≤ z) (hR : 0 ≤ R) :
    z * |kernelPartial R z| ≤ |amp R| + 107/√z := by
  have hz' : 0 < z := by linarith
  rw [← abs_of_pos hz',← abs_mul,abs_of_pos hz',partial_identity hR]
  refine (abs_add_le _ _).trans (add_le_add ?_ (derivative_estimate_large hR hz))
  rw [abs_neg,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

private lemma kernelPartial_pos_bound (hz : 0 ≤ z) (hR : 0 ≤ R) :
    |kernelPartial R z| ≤ 110 := by
  rcases le_total z 4 with h|h
  · exact kernelPartial_small hz h hR
  have h₁ : 1 ≤ √z := (Real.le_sqrt zero_le_one hz).mpr (by linarith)
  have h₂ := div_le_self (by norm_num : (0:ℝ) ≤ 107) h₁
  have h₃ := kernelPartial_large h hR
  nlinarith [amp_bound hR,abs_nonneg (kernelPartial R z)]

theorem kernelPartial_bound (z : ℝ) (hR : 0 ≤ R) : |kernelPartial R z| ≤ 110 := by
  rcases le_total 0 z with hz|hz
  · exact kernelPartial_pos_bound hz hR
  simpa only [kernelPartial_neg,abs_neg] using kernelPartial_pos_bound (neg_nonneg.mpr hz) hR

theorem kernel_bound (z : ℝ) : |kernel z| ≤ 110 :=
  le_of_tendsto (kernel_tendsto z).abs
    ((eventually_ge_atTop (0:ℝ)).mono fun _ hR => kernelPartial_bound _ hR)

private lemma kernel_decay_pos (hz : 0 ≤ z) : z^(3/2:ℝ) * |kernel z| ≤ 880 := by
  rcases le_total z 4 with h|h
  · have h₁ : √z ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
    rw [three_halves hz]
    exact (mul_le_mul (mul_le_mul h h₁ (by positivity) (by norm_num))
      (kernel_bound _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hz' : 0 < z := by linarith
  have h₁ := le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul (kernel_tendsto z).abs)
    (amp_tendsto.abs.add (tendsto_const_nhds (x := 107/√z)))
    ((eventually_ge_atTop (0:ℝ)).mono fun _ hR => kernelPartial_large h hR)
  rw [abs_zero,zero_add,le_div_iff₀ (Real.sqrt_pos.mpr hz')] at h₁
  rw [three_halves hz]
  linarith

theorem kernel_decay (z : ℝ) : |z|^(3/2:ℝ) * |kernel z| ≤ 880 := by
  rcases le_total 0 z with hz|hz
  · rw [abs_of_nonneg hz]
    exact kernel_decay_pos hz
  rw [abs_of_nonpos hz]
  simpa only [kernel_neg,abs_neg] using kernel_decay_pos (neg_nonneg.mpr hz)

end Kpz.Profile.Step
