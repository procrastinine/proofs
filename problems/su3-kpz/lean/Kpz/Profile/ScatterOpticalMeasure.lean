import Kpz.Profile.ScatterOpticalSymmetry
import Kpz.Transport.MomentsKernel

/-!
# The optical coefficient and the limiting current law

We normalize the density by integrating the kernel for the second
spatial moment against it. The integral is finite for all times
although the law itself has infinite mass.
-/

noncomputable section
open Matrix Filter Set MeasureTheory
open scoped Topology ENNReal ComplexConjugate

namespace Kpz.Profile.Optical
open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum

variable {G : ℝ → ℝ} {μ : Measure ℝ}

def coefficient (G : ℝ → ℝ) : ℝ := G 0 / (2 * momentNormalizer (4/3))

lemma coefficient_pos (h : 0 < G 0) : 0 < coefficient G :=
  div_pos h (mul_pos (by norm_num) (momentNormalizer_pos (by norm_num) (by norm_num)))

def limitMeasure (G : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun y : ℝ => ENNReal.ofReal (coefficient G * |y|^(-1/3:ℝ)))

lemma symmetric_limit (G : ℝ → ℝ) :
    (limitMeasure G).map (fun x => -x) = limitMeasure G :=
  symmetric_density (Measure.map_neg_eq_self volume) (by fun_prop)
    (fun y => by simp only [abs_neg])

def rescaled (μ : Measure ℝ) (v : ℝ) : Measure ℝ :=
  ENNReal.ofReal (v ^ (-2/3:ℝ)) • μ.map (fun w => w/v)

instance rescaled_finite [IsFiniteMeasure μ] (v : ℝ) : IsFiniteMeasure (rescaled μ v) :=
  Measure.smul_finite _ ENNReal.ofReal_ne_top

lemma rescaled_interval {v r : ℝ} (hv : 0 < v) :
    (rescaled μ v).real (Icc (-r) r) = v^(-2/3:ℝ) * μ.real (Icc (-(r*v)) (r*v)) := by
  have he : (fun w => w/v) ⁻¹' (Icc (-r) r) = Icc (-(r*v)) (r*v) := by
    ext w
    simp only [mem_preimage,mem_Icc,le_div_iff₀ hv,div_le_iff₀ hv,neg_mul]
  simp only [rescaled, Measure.real, smul_apply, smul_eq_mul,
    Measure.map_apply (by fun_prop : Measurable fun w : ℝ => w/v) measurableSet_Icc,
    he, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hv.le _)]

lemma rescaled_integral {v : ℝ} (hv : 0 < v) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ y, f y ∂rescaled μ v) = v^(-2/3:ℝ) * ∫ w, f (w/v) ∂μ := by
  rw [rescaled, integral_smul_measure, ENNReal.toReal_ofReal (Real.rpow_nonneg hv.le _),
    smul_eq_mul,integral_map (by fun_prop) hf.aestronglyMeasurable]

lemma finite_kernel [IsFiniteMeasure μ] (t : ℝ) : Integrable (kernT t) μ :=
  (integrable_const (t^2)).mono' (measurable_kernT t).aestronglyMeasurable
    (ae_of_all _ fun w => by rw [Real.norm_of_nonneg (kernT_nonneg _ _)]; exact kernT_le _ _)

private lemma integral_even {f : ℝ → ℝ} (he : ∀ x, f (-x) = f x)
    (hi : IntegrableOn f (Ioi 0)) :
    Integrable f ∧ (∫ x, f x) = 2 * ∫ x in Ioi 0, f x := by
  have hs : IntegrableOn f (Iic 0) := by
    apply (integrableOn_Iic_iff_integrableOn_Iio).mpr
    simpa only [he,neg_Ioi,neg_zero] using hi.comp_neg
  have hn := integral_comp_neg_Iic 0 f
  simp only [he,neg_zero] at hn
  constructor
  · simpa using hs.union hi
  · rw [← setIntegral_univ (f := f), ← Iic_union_Ioi (a := (0:ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hs hi, hn,two_mul]

private lemma kernel_density (G : ℝ → ℝ) (t y : ℝ) :
    coefficient G * |y|^(-1/3:ℝ) * kernT t y =
      (2 * coefficient G) * ((1-Real.cos (y*t)) * weight (4/3) y) := by
  by_cases hy : y = 0
  · simp [hy,Real.zero_rpow (by norm_num : (-1/3:ℝ) ≠ 0)]
  have he : weight (4/3) y * y^2 = |y|^(-1/3:ℝ) := by
    rw [weight,←sq_abs y,← Real.rpow_natCast |y| 2,←Real.rpow_add (abs_pos.mpr hy)]
    norm_num
  rw [kernT,ite_eq_right hy,← he]
  field_simp

lemma limit_kernel (h : 0 < G 0) (t : ℝ) :
    Integrable (kernT t) (limitMeasure G) ∧
      (∫ y, kernT t y ∂limitMeasure G) = 2 * G 0 * |t|^(4/3:ℝ) := by
  have hd : Measurable (fun y : ℝ => ENNReal.ofReal (coefficient G * |y|^(-1/3:ℝ))) := by
    fun_prop
  have hp (y : ℝ) : 0 ≤ coefficient G * |y|^(-1/3:ℝ) :=
    mul_nonneg (coefficient_pos h).le (Real.rpow_nonneg (abs_nonneg _) _)
  obtain ⟨hi,he⟩ := fractionalKernel_dilate (by norm_num : (0:ℝ)<4/3) (by norm_num) t
  obtain ⟨hi',he'⟩ := integral_even (by intro x; simp [weight, neg_mul]) hi
  rw [he] at he'
  rw [limitMeasure,integrable_withDensity_iff_integrable_smul' hd (by simp),
    integral_withDensity_eq_integral_toReal_smul hd (by simp)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hp _), kernel_density]
  refine ⟨hi'.const_mul _,?_⟩
  rw [integral_const_mul, he',coefficient]
  have hM := momentNormalizer_pos (by norm_num : (0:ℝ)<4/3) (by norm_num)
  field_simp

lemma limit_interval (h : 0 < G 0) {r : ℝ} (hr : 0 ≤ r) :
    (limitMeasure G).real (Icc (-r) r) = 3 * coefficient G * r^(2/3:ℝ) := by
  have hp (y : ℝ) : 0 ≤ coefficient G * |y|^(-1/3:ℝ) :=
    mul_nonneg (coefficient_pos h).le (Real.rpow_nonneg (abs_nonneg _) _)
  have hi : (Icc (-r) r).indicator (fun x : ℝ => |x|^(-1/3:ℝ)) =
      fun x : ℝ => (Iic r).indicator (fun y => y^(-1/3:ℝ)) |x| := by
    ext x
    simp only [indicator_apply,mem_Icc,mem_Iic,←abs_le]
  rw [Measure.real,limitMeasure,withDensity_apply _ measurableSet_Icc,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) (by apply Measurable.aestronglyMeasurable; fun_prop),integral_const_mul,
    ← integral_indicator measurableSet_Icc,hi,
    integral_comp_abs (f := (Iic r).indicator (fun y => y^(-1/3:ℝ))),
    integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    inter_comm,Ioi_inter_Iic,← intervalIntegral.integral_of_le hr,
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -1/3)),show (-1/3:ℝ)+1 = 2/3 by norm_num,
    Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]
  ring

lemma limit_interval_finite (h : 0 < G 0) {r : ℝ} (hr : 0 < r) :
    limitMeasure G (Icc (-r) r) < ∞ := by
  have hp : 0 < (limitMeasure G).real (Icc (-r) r) := by
    rw [limit_interval h hr.le]
    have := coefficient_pos h
    positivity
  exact (ENNReal.toReal_pos_iff.mp hp).2

end Kpz.Profile.Optical
