import Kpz.Profile.ScatterOpticalJoint
import Kpz.Profile.ScatterOpticalContinuity

/-!
# The optical density after momentum averaging

For the current through one bond the kernel gives the first absolute
spatial moment. Its time exponent is two thirds, so the limiting
density vanishes like the cube root of frequency.
-/
noncomputable section
open Matrix Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.Optical
open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ : Measure ℝ}

def localCoefficient (G : ℝ → ℝ) : ℝ :=
  momentCoefficient G 1 / (4*momentNormalizer (2/3))

lemma localCoefficient_pos (h : 0 < momentCoefficient G 1) :
    0 < localCoefficient G :=
  div_pos h (mul_pos (by norm_num) (momentNormalizer_pos (by norm_num) (by norm_num)))

def localLimit (G : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun y : ℝ => ENNReal.ofReal (localCoefficient G * |y|^(1/3:ℝ)))

def rescaledLocal (μ : Measure ℝ) (v : ℝ) : Measure ℝ :=
  ENNReal.ofReal (v^(-2/3:ℝ)) • rescaled μ v

instance rescaledLocal_finite [IsFiniteMeasure μ] (v : ℝ) :
    IsFiniteMeasure (rescaledLocal μ v) :=
  Measure.smul_finite _ ENNReal.ofReal_ne_top

lemma rescaledLocal_integral {v : ℝ} (hv : 0 < v) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂rescaledLocal μ v) = v^(-4/3:ℝ) * ∫ w, f (w/v) ∂μ := by
  rw [rescaledLocal,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hv.le _),rescaled_integral hv f hf,
    ←mul_assoc,← Real.rpow_add hv]
  norm_num

lemma rescaledLocal_interval {v : ℝ} (hv : 0 < v) :
    (rescaledLocal μ v).real (Icc (-1) 1) = v^(-4/3:ℝ) * μ.real (Icc (-v) v) := by
  have he : (rescaledLocal μ v).real (Icc (-1) 1) =
      v^(-2/3:ℝ) * (rescaled μ v).real (Icc (-1) 1) := by
    rw [rescaledLocal,Measure.real,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hv.le _)]
    rfl
  rw [he,rescaled_interval hv,one_mul,←mul_assoc,←Real.rpow_add hv]
  norm_num

lemma local_symmetric (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    (localCurrent hH h0 ht).map (fun x => -x) = localCurrent hH h0 ht := by
  ext S hs
  have hm : Measurable (fun x : ℝ => -x) := by fun_prop
  rw [Measure.map_apply hm hs,localCurrent_apply hH h0 ht (hm hs),
    localCurrent_apply hH h0 ht hs]
  apply lintegral_congr_ae
  filter_upwards [ae_brillouin_Dk] with k hk
  rw [←Measure.map_apply hm hs,symmetric_current_of_dispersion hH h0 ht hk]

lemma local_scaled_symmetric (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (v : ℝ) :
    (rescaledLocal (localCurrent hH h0 ht) v).map (fun x => -x) =
      rescaledLocal (localCurrent hH h0 ht) v := by
  rw [rescaledLocal,Measure.map_smul _ (by fun_prop)]
  exact congrArg (_ • ·) (symmetric_rescale (local_symmetric hH h0 ht) _ _)

lemma local_scaled_kernel (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {v : ℝ} (hv : 0 < v) (t : ℝ) :
    (∫ x, kernT t x ∂rescaledLocal (localCurrent hH h0 ht) v) =
      v^(2/3:ℝ) * bondVariance q (|t|/v) := by
  have hs := cut_kernel_formula hd hH h0 ht (|t|/v)
  rw [rescaledLocal,integral_smul_measure,smul_eq_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hv.le _),scaled_kernel hv,hs.1,hs.2,
    ←mul_assoc,←Real.rpow_add hv]
  norm_num

private lemma local_integrand (G : ℝ → ℝ) (t y : ℝ) :
    localCoefficient G * |y|^(1/3:ℝ) * kernT t y =
      (2*localCoefficient G)*((1-Real.cos (|y| * t))*weight (2/3) |y|) := by
  by_cases hy : y = 0
  · simp [hy]
  have he : weight (2/3) |y| * y^2 = |y|^(1/3:ℝ) := by
    rw [weight,abs_abs,←sq_abs y,←Real.rpow_natCast |y| 2,
      ←Real.rpow_add (abs_pos.mpr hy)]
    norm_num
  have hc : Real.cos (|y| * t) = Real.cos (y*t) := by
    rcases abs_cases y with ⟨h,_⟩|⟨h,_⟩
    · rw [h]
    rw [h,neg_mul,Real.cos_neg]
  rw [kernT,ite_eq_right hy,hc,←he]
  field_simp

lemma local_limit_kernel (h : 0 < momentCoefficient G 1) (t : ℝ) :
    (∫ y, kernT t y ∂localLimit G) = momentCoefficient G 1 * |t|^(2/3:ℝ) := by
  have hd : Measurable (fun y : ℝ => ENNReal.ofReal (localCoefficient G * |y|^(1/3:ℝ))) := by
    fun_prop
  have hp (y : ℝ) : 0 ≤ localCoefficient G * |y|^(1/3:ℝ) :=
    mul_nonneg (localCoefficient_pos h).le (Real.rpow_nonneg (abs_nonneg _) _)
  have he := (fractionalKernel_dilate (by norm_num : (0:ℝ)<2/3) (by norm_num) t).2
  rw [localLimit,integral_withDensity_eq_integral_toReal_smul hd (by simp)]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (hp _),local_integrand]
  rw [integral_const_mul,integral_comp_abs
    (f := fun y => (1-Real.cos (y*t))*weight (2/3) y),he,localCoefficient]
  have hM := momentNormalizer_pos (by norm_num : (0:ℝ)<2/3) (by norm_num)
  field_simp
  norm_num

lemma local_limit_bound (h : 0 < momentCoefficient G 1) :
    TransformBound (localLimit G) (momentCoefficient G 1) := by
  refine ⟨symmetric_density (Measure.map_neg_eq_self volume) (by fun_prop)
    (fun x => by simp only [abs_neg]),?_,?_⟩
  · intro t
    by_cases ht : t = 0
    · rw [ht,show kernT 0 = (fun _ => 0) by ext; simp [kernT]]
      exact integrable_zero _ _ _
    by_contra hi
    have hx := local_limit_kernel h t
    rw [integral_undef hi] at hx
    have hp := abs_pos.mpr ht
    exact (show 0 < momentCoefficient G 1 * |t|^(2/3:ℝ) by positivity).ne hx
  intro t ht
  rw [local_limit_kernel h]
  exact mul_le_of_le_one_right h.le (Real.rpow_le_one (abs_nonneg t) ht (by norm_num))

lemma local_limit_interval (h : 0 < momentCoefficient G 1) {r : ℝ} (hr : 0 ≤ r) :
    (localLimit G).real (Icc (-r) r) = 3/2 * localCoefficient G * r^(4/3:ℝ) := by
  have hp (y : ℝ) : 0 ≤ localCoefficient G * |y|^(1/3:ℝ) :=
    mul_nonneg (localCoefficient_pos h).le (Real.rpow_nonneg (abs_nonneg _) _)
  have hi : (Icc (-r) r).indicator (fun x : ℝ => |x|^(1/3:ℝ)) =
      fun x : ℝ => (Iic r).indicator (fun y => y^(1/3:ℝ)) |x| := by
    ext x
    simp only [indicator_apply,mem_Icc,mem_Iic,←abs_le]
  rw [Measure.real,localLimit,withDensity_apply _ measurableSet_Icc,
    ←integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) (by fun_prop),integral_const_mul,
    ←integral_indicator measurableSet_Icc,hi,
    integral_comp_abs (f := (Iic r).indicator (fun y => y^(1/3:ℝ))),
    integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
    inter_comm,Ioi_inter_Iic,←intervalIntegral.integral_of_le hr,
    integral_rpow (Or.inl (by norm_num : (-1:ℝ)<1/3)),show (1/3:ℝ)+1 = 4/3 by norm_num,
    Real.zero_rpow (by norm_num : (4/3:ℝ) ≠ 0)]
  ring

end Kpz.Profile.Optical
