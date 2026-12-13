module

public import Kpz.Profile.WaveStepTail

/-!
# The real step kernel and its one-sided limits

The oscillatory sine integral is odd and continuous away from zero.
Its nonzero right limit comes from the elementary sine integral.
The mixed term has no jump since it converges locally uniformly.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal ContDiff

namespace Kpz.Profile.Step

def kernelPartial (R z : ℝ) := ∫ p in (0:ℝ)..R, carrier z p * (1 - cos (p^(3/2:ℝ)))

def kernel (z : ℝ) := if 0 < z then π/2 - mixedLimit z
  else if z < 0 then -(π/2 - mixedLimit (-z)) else 0

variable {z R : ℝ}

lemma kernelPartial_neg (R z : ℝ) : kernelPartial R (-z) = -kernelPartial R z := by
  simp only [kernelPartial,carrier_neg,neg_mul,intervalIntegral.integral_neg]

lemma kernelPartial_zero (R : ℝ) : kernelPartial R 0 = 0 := by simp [kernelPartial,carrier]

lemma kernel_neg (z : ℝ) : kernel (-z) = -kernel z := by
  rcases lt_trichotomy 0 z with hz|hz|hz
  · simp [kernel,hz,hz.not_gt]
  · simp [kernel,← hz]
  simp [kernel,hz,hz.not_gt]

lemma kernel_zero : kernel 0 = 0 := by simp [kernel]

lemma kernel_measurable : Measurable kernel := by
  unfold kernel
  have hc := mixed_continuous.measurable
  exact Measurable.ite measurableSet_Ioi (by fun_prop)
    (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const)

lemma kernelPartial_eq (hz : 0 < z) (R : ℝ) :
    kernelPartial R z = sineIntegral (z*R) - mixedIntegral R z := by
  have hi : IntervalIntegrable (fun p => z * sinc (z*p)) volume 0 R :=
    (carrier_continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  rw [← sineIntegral_scale hz.ne',mixedIntegral,← intervalIntegral.integral_sub hi
    (mix_integrable _ _ _),kernelPartial]
  exact intervalIntegral.integral_congr fun _ _ => by unfold mix carrier;ring

private lemma kernel_tendsto_pos (hz : 0 < z) :
    Tendsto (fun R => kernelPartial R z) atTop (𝓝 (kernel z)) := by
  rw [kernel,ite_eq_left hz]
  simp_rw [kernelPartial_eq hz]
  exact (sineIntegral_tendsto.comp (tendsto_id.const_mul_atTop hz)).sub (mixed_tendsto z)

theorem kernel_tendsto (z : ℝ) : Tendsto (fun R => kernelPartial R z) atTop (𝓝 (kernel z)) := by
  rcases lt_trichotomy 0 z with hz|hz|hz
  · exact kernel_tendsto_pos hz
  · simp [← hz,kernelPartial_zero,kernel_zero]
  simpa only [kernelPartial_neg,kernel_neg,neg_neg] using
    (kernel_tendsto_pos (neg_pos.mpr hz)).neg

lemma kernel_continuousAt_pos (hz : 0 < z) : ContinuousAt kernel z := by
  refine (continuousAt_const.sub mixed_continuous.continuousAt).congr_of_eventuallyEq
    (f := fun x => π/2 - mixedLimit x) ?_
  filter_upwards [Ioi_mem_nhds hz] with x hx
  exact ite_eq_left hx

theorem kernel_continuousAt (hz : z ≠ 0) : ContinuousAt kernel z := by
  rcases lt_or_gt_of_ne hz with hz|hz
  · have h : ContinuousAt (fun x => -kernel (-x)) z :=
      ((kernel_continuousAt_pos (neg_pos.mpr hz)).comp continuous_neg.continuousAt).neg
    simpa only [kernel_neg,neg_neg] using h
  exact kernel_continuousAt_pos hz

theorem kernel_centre : Tendsto kernel (𝓝[>] 0) (𝓝 (π/2)) := by
  have he := (tendsto_const_nhds (x := π/2)).sub
    ((mixed_continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  rw [mixed_zero,sub_zero] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (ite_eq_left hx).symm

private lemma mixed_local (hz : |z| ≤ 4) (hR : 0 ≤ R) (hR' : R ≤ 25) :
    |mixedIntegral R z| ≤ 100 := by
  have h : |mixedIntegral R z| ≤ 4 * |R - 0| := by
    rw [← Real.norm_eq_abs,mixedIntegral]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro p _
    rw [Real.norm_eq_abs,mix,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
      ((carrier_abs z p).trans hz)
  rw [sub_zero,abs_of_nonneg hR] at h
  linarith

lemma kernelPartial_small (hz : 0 ≤ z) (hz' : z ≤ 4) (hR : 0 ≤ R) :
    |kernelPartial R z| ≤ 110 := by
  rcases hz.eq_or_lt with hz|hz
  · simp [← hz,kernelPartial_zero]
  have ha : |z| ≤ 4 := by rwa [abs_of_pos hz]
  have h : |mixedIntegral R z| ≤ 101 := by
    rcases le_total R 25 with h|h
    · exact (mixed_local ha hR h).trans (by norm_num)
    have hb : (|z|+1)^2 ≤ 25 := by nlinarith [abs_nonneg z]
    have ht := mixed_tail hb h
    rw [Real.dist_eq] at ht
    have hc := abs_sub_abs_le_abs_sub (mixedIntegral R z) (mixedIntegral 25 z)
    linarith [mixed_local ha (by norm_num : (0:ℝ) ≤ 25) le_rfl]
  rw [kernelPartial_eq hz]
  exact (abs_sub _ _).trans (by
    linarith [sineIntegral_bound (mul_nonneg hz.le hR),Real.pi_le_four])

end Kpz.Profile.Step
