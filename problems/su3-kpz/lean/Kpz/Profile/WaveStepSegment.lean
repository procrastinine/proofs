module

public import Kpz.Profile.WaveStepPlancherel

/-!
# The elementary displacement of a step

Moving the jump from zero to z produces a signed interval. Taking the
inverse Fourier transform uses the positive sign in the exponential.
The sum of the transforms at z and -z fixes the sign of the response.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal ContDiff

namespace Kpz.Profile.Step

def segment (z x : ℝ) : ℝ := (if x < z then 1 else 0) - (if x < 0 then 1 else 0)

lemma segment_abs (z x : ℝ) : |segment z x| ≤ 1 := by
  unfold segment
  split_ifs <;> norm_num

lemma segment_nonneg {z : ℝ} (hz : 0 ≤ z) :
    segment z = (Ico 0 z).indicator (fun _ => 1) := by
  ext x
  by_cases hx : x < 0
  · have hn : x ∉ Ico 0 z := fun h => hx.not_ge h.1
    simp [segment,hx,hx.trans_le hz,hn]
  by_cases hy : x < z
  · have hm : x ∈ Ico 0 z := ⟨not_lt.mp hx,hy⟩
    simp [segment,hx,hy,hm]
  have hn : x ∉ Ico 0 z := fun h => hy h.2
  simp [segment,hx,hy,hn]

lemma segment_nonpos {z : ℝ} (hz : z ≤ 0) :
    segment z = -(Ico z 0).indicator (fun _ => 1) := by
  ext x
  by_cases hx : x < z
  · have hn : x ∉ Ico z 0 := fun h => hx.not_ge h.1
    simp [segment,hx,hx.trans_le hz,hn]
  by_cases hy : x < 0
  · have hm : x ∈ Ico z 0 := ⟨not_lt.mp hx,hy⟩
    simp [segment,hx,hy,hm]
  have hn : x ∉ Ico z 0 := fun h => hy h.2
  simp [segment,hx,hy,hn]

lemma segment_integrable (z : ℝ) : Integrable (segment z) := by
  rcases le_total 0 z with hz|hz
  · rw [segment_nonneg hz,integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (by simp)
  rw [segment_nonpos hz]
  apply Integrable.neg
  rw [integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by simp)

lemma segment_integral (z : ℝ) : (∫ x, ‖segment z x‖) = |z| := by
  rcases le_total 0 z with hz|hz
  · simp_rw [segment_nonneg hz,norm_indicator_eq_indicator_norm,norm_one]
    rw [integral_indicator_const _ measurableSet_Ico,volume_real_Ico,sub_zero,max_eq_left hz,
      smul_eq_mul,mul_one,abs_of_nonneg hz]
  simp_rw [segment_nonpos hz,Pi.neg_apply,norm_neg,norm_indicator_eq_indicator_norm,norm_one]
  rw [integral_indicator_const _ measurableSet_Ico,volume_real_Ico,zero_sub,
    max_eq_left (neg_nonneg.mpr hz),smul_eq_mul,mul_one,abs_of_nonpos hz]

lemma segment_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (z : ℝ) :
    (∫ x, segment z x • g x) = ∫ x in (0:ℝ)..z, g x := by
  have he (a b : ℝ) : (fun x => ((Ico a b).indicator (fun _ => (1:ℝ)) x) • g x) =
      (Ico a b).indicator g := by
    ext x
    by_cases hx : x ∈ Ico a b <;> simp [hx]
  rcases le_total 0 z with hz|hz
  · rw [segment_nonneg hz,he,integral_indicator measurableSet_Ico,integral_Ico_eq_integral_Ioc,
      intervalIntegral.integral_of_le hz]
  simp_rw [segment_nonpos hz,Pi.neg_apply,neg_smul]
  rw [integral_neg,he,integral_indicator measurableSet_Ico,integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_ge hz]

def angular (ξ : ℝ) := 2*π*ξ

lemma angular_ne {ξ : ℝ} (h : ξ ≠ 0) : angular ξ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') h

lemma inverse_integral (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕⁻ f ξ = ∫ x, Complex.exp ((angular ξ * (x:ℝ) : ℝ) * Complex.I) * f x := by
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [show -2 * π * x * -ξ = angular ξ * x by unfold angular; ring,smul_eq_mul]

lemma segment_transform {ξ : ℝ} (h : ξ ≠ 0) (z : ℝ) :
    𝓕⁻ (fun x => (segment z x : ℂ)) ξ =
      (Complex.exp ((angular ξ * z:ℝ) * Complex.I) - 1) / (angular ξ * Complex.I) := by
  rw [inverse_integral]
  let g (x : ℝ) := Complex.exp (((angular ξ : ℂ) * Complex.I) * x)
  have he (x : ℝ) : Complex.exp ((angular ξ * x : ℝ) * Complex.I) * ↑(segment z x) =
      segment z x • g x := by
    rw [Complex.real_smul,mul_comm]
    dsimp only [g]
    push_cast
    ring_nf
  simp_rw [he]
  rw [segment_test]
  unfold g
  rw [integral_exp_mul_complex (mul_ne_zero (Complex.ofReal_ne_zero.mpr (angular_ne h))
    Complex.I_ne_zero),Complex.ofReal_zero,mul_zero,Complex.exp_zero,Complex.ofReal_mul]
  ring_nf

lemma segment_transform_pair {ξ : ℝ} (h : ξ ≠ 0) (z : ℝ) :
    𝓕⁻ (fun x => (segment z x : ℂ)) ξ + 𝓕⁻ (fun x => (segment (-z) x : ℂ)) ξ =
      2 * Complex.I * (1 - (Real.cos (angular ξ*z) : ℂ)) / (angular ξ : ℂ) := by
  rw [segment_transform h,segment_transform h,mul_neg,Complex.ofReal_neg,
    Complex.exp_mul_I,Complex.exp_mul_I,Complex.sin_neg,Complex.cos_neg,
    Complex.ofReal_cos,← add_div]
  rw [div_mul_eq_div_div,div_eq_mul_inv _ Complex.I,Complex.inv_I,div_eq_mul_inv,
    div_eq_mul_inv]
  ring

end Kpz.Profile.Step
