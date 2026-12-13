module

public import Kpz.Profile.WaveStepOscillatory
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# A step as a mixture over signed frequencies

Each nonzero frequency contributes a dilate of the same odd kernel.
The zero frequency contributes zero. This gives the one-sided value
at the origin even when a zero-frequency atom is allowed.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal

namespace Kpz.Profile.Step

def radius (ω : ℝ) := |ω|^(2/3:ℝ)

def profile (μ : ProbabilityMeasure ℝ) (x : ℝ) :=
  (∫ ω, kernel (x / radius ω) ∂(μ : Measure ℝ)) / π

def partialProfile (μ : ProbabilityMeasure ℝ) (R x : ℝ) :=
  (∫ ω, kernelPartial (radius ω * R) (x / radius ω) ∂(μ : Measure ℝ)) / π

variable {x ω R : ℝ} (μ : ProbabilityMeasure ℝ)

lemma radius_zero : radius 0 = 0 := by
  rw [radius,abs_zero,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]

lemma radius_pow (ω : ℝ) : (radius ω)^(3/2:ℝ) = |ω| := by
  rw [radius,← Real.rpow_mul (abs_nonneg ω),show (2/3:ℝ)*(3/2) = 1 by norm_num,Real.rpow_one]

lemma radius_pos (hω : ω ≠ 0) : 0 < radius ω := Real.rpow_pos_of_pos (abs_pos.mpr hω) _

lemma radius_nonneg (ω : ℝ) : 0 ≤ radius ω := Real.rpow_nonneg (abs_nonneg ω) _

lemma radius_continuous : Continuous radius :=
  continuous_abs.rpow_const (fun _ => Or.inr (by norm_num))

lemma kernelPartial_continuous : Continuous (Function.uncurry kernelPartial) := by
  let F (x : ℝ × ℝ) (p : ℝ) := carrier x.2 p * (1 - cos (p^(3/2:ℝ)))
  have hf : Continuous (Function.uncurry F) := by
    have hc : Continuous fun y : (ℝ × ℝ) × ℝ => carrier y.1.2 y.2 :=
      carrier_continuous.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact hc.mul (by fun_prop (disch := norm_num))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf continuous_fst

lemma profile_odd (x : ℝ) : profile μ (-x) = -profile μ x := by
  simp only [profile,neg_div,kernel_neg,integral_neg]

lemma profile_zero : profile μ 0 = 0 := by simp [profile,kernel_zero]

lemma profile_integrand (x : ℝ) : Measurable (fun ω => kernel (x / radius ω)) :=
  kernel_measurable.comp (measurable_const.div radius_continuous.measurable)

lemma partial_integrand (R x : ℝ) :
    Measurable (fun ω => kernelPartial (radius ω * R) (x / radius ω)) :=
  kernelPartial_continuous.measurable.comp
    ((radius_continuous.measurable.mul_const R).prodMk
      (measurable_const.div radius_continuous.measurable))

lemma partialProfile_bound (hR : 0 ≤ R) (x : ℝ) : |partialProfile μ R x| ≤ 110/π := by
  rw [partialProfile,abs_div,abs_of_pos Real.pi_pos,← Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ := (μ : Measure ℝ)) (f := fun ω => kernelPartial (radius ω * R) (x / radius ω))
    (.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact kernelPartial_bound _ (mul_nonneg (radius_nonneg ω) hR))

lemma profile_bound (x : ℝ) : |profile μ x| ≤ 110/π := by
  rw [profile,abs_div,abs_of_pos Real.pi_pos,← Real.norm_eq_abs]
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
    (μ := (μ : Measure ℝ)) (f := fun ω => kernel (x / radius ω))
    (.of_forall fun _ => by rw [Real.norm_eq_abs];exact kernel_bound _)

theorem partialProfile_tendsto (x : ℝ) :
    Tendsto (fun R => partialProfile μ R x) atTop (𝓝 (profile μ x)) := by
  unfold profile partialProfile
  refine Tendsto.div_const (tendsto_integral_filter_of_norm_le_const
    (.of_forall fun R => (partial_integrand R x).aestronglyMeasurable) ?_ ?_) _
  · refine ⟨110,?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    filter_upwards with ω
    rw [Real.norm_eq_abs]
    exact kernelPartial_bound _ (mul_nonneg (radius_nonneg _) hR)
  filter_upwards with ω
  by_cases hω : ω = 0
  · simp [hω,radius_zero,kernelPartial_zero,kernel_zero]
  exact (kernel_tendsto _).comp (tendsto_id.const_mul_atTop (radius_pos hω))

theorem profile_continuousAt (hx : x ≠ 0) : ContinuousAt (profile μ) x := by
  unfold ContinuousAt profile
  refine Tendsto.div_const (tendsto_integral_filter_of_norm_le_const
    (.of_forall fun r => (profile_integrand r).aestronglyMeasurable)
    ⟨110,.of_forall fun _ => .of_forall fun _ => by
      rw [Real.norm_eq_abs];exact kernel_bound _⟩ ?_) _
  filter_upwards with ω
  by_cases hω : ω = 0
  · simp [hω,radius_zero,kernel_zero]
  have hc : ContinuousAt (fun a : ℝ => a / radius ω) x := by fun_prop
  exact (kernel_continuousAt (div_ne_zero hx (radius_pos hω).ne')).tendsto.comp hc.tendsto

theorem profile_centre :
    Tendsto (profile μ) (𝓝[>] 0) (𝓝 ((μ : Measure ℝ).real ({0}ᶜ) / 2)) := by
  let f := ({0}ᶜ : Set ℝ).indicator (fun _ => π/2)
  have he : (∫ ω, f ω ∂(μ : Measure ℝ)) / π = (μ : Measure ℝ).real ({0}ᶜ) / 2 := by
    unfold f
    rw [integral_indicator_const _ (measurableSet_singleton _).compl,smul_eq_mul]
    field_simp
  rw [← he]
  unfold profile
  refine Tendsto.div_const (tendsto_integral_filter_of_norm_le_const
    (.of_forall fun r => (profile_integrand r).aestronglyMeasurable)
    ⟨110,.of_forall fun _ => .of_forall fun _ => by
      rw [Real.norm_eq_abs];exact kernel_bound _⟩ ?_) _
  filter_upwards with ω
  by_cases hω : ω = 0
  · simp [hω,f,radius_zero,kernel_zero]
  have hd : Tendsto (fun x : ℝ => x / radius ω) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hn : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using hn.div_const (radius ω)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_pos hx (radius_pos hω)
  rw [show f ω = π/2 from indicator_of_mem (show ω ∈ ({0}ᶜ : Set ℝ) from hω) _]
  exact kernel_centre.comp hd

lemma profile_measurable : Measurable (profile μ) := by
  have hm : Measurable (fun y : ℝ × ℝ => kernel (y.1 / radius y.2)) :=
    kernel_measurable.comp (measurable_fst.div (radius_continuous.measurable.comp measurable_snd))
  exact (StronglyMeasurable.integral_prod_right (ν := (μ : Measure ℝ))
    (f := fun x ω => kernel (x / radius ω)) hm.stronglyMeasurable).measurable.div_const π

lemma weighted_kernel (x ω : ℝ) :
    |x|^(3/2:ℝ) * |kernel (x / radius ω)| ≤ 880 * |ω| := by
  by_cases hω : ω = 0
  · simp [hω,radius_zero,kernel_zero]
  have h := kernel_decay (x / radius ω)
  rw [abs_div,abs_of_pos (radius_pos hω),Real.div_rpow (abs_nonneg _) (radius_nonneg _),
    radius_pow,div_mul_eq_mul_div,div_le_iff₀ (abs_pos.mpr hω)] at h
  exact h

lemma weighted_profile (hi : Integrable (fun ω : ℝ => |ω|) (μ : Measure ℝ)) (x : ℝ) :
    |x|^(3/2:ℝ) * |profile μ x| ≤
      880 * (∫ ω, |ω| ∂(μ : Measure ℝ)) / π := by
  have hj := hi.const_mul 880
  have hk : Integrable (fun ω => kernel (x / radius ω)) (μ : Measure ℝ) :=
    Integrable.of_bound (profile_integrand x).aestronglyMeasurable 110
      (.of_forall fun _ => by rw [Real.norm_eq_abs];exact kernel_bound _)
  rw [profile,abs_div,abs_of_pos Real.pi_pos,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ Real.pi_pos.le
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)).trans ?_
  rw [← integral_const_mul,← integral_const_mul]
  exact integral_mono (hk.abs.const_mul _) hj (weighted_kernel x)

theorem profile_decay (hi : Integrable (fun ω : ℝ => |ω|) (μ : Measure ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |profile μ x| ≤ C * (1 + |x|)^(-(3/2):ℝ) := by
  let M := 880 * (∫ ω, |ω| ∂(μ : Measure ℝ)) / π
  have hm : 0 ≤ M := by unfold M;positivity
  let D := (2:ℝ)^(3/2:ℝ)
  have hd : 0 < D := by unfold D; positivity
  refine ⟨D*(M+110/π),by positivity,?_⟩
  intro x
  rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  rcases le_total |x| 1 with hx|hx
  · have he : (1+|x|)^(3/2:ℝ) ≤ D :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    exact (mul_le_mul (profile_bound μ x) he (by positivity) (by positivity)).trans
      (by nlinarith)
  have he : (1+|x|)^(3/2:ℝ) ≤ D * |x|^(3/2:ℝ) := by
    unfold D
    rw [← Real.mul_rpow (by norm_num) (abs_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  refine (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans ?_
  rw [mul_left_comm,mul_comm |profile μ x|]
  exact mul_le_mul_of_nonneg_left ((weighted_profile μ hi x).trans
    (le_add_of_nonneg_right (by positivity))) hd.le

end Kpz.Profile.Step
