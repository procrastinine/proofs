module

public import Kpz.Profile.WaveFrequencyWindow
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Recovering probability tails from the truncated second moment

Integrating the moment over all larger radii gives the mean of
the squared frequency clipped at the cutoff. Its contribution
from frequencies inside the interval is the truncated moment
itself. This argument does not need an untruncated second moment.
-/

@[expose] public section
noncomputable section

open Real Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.Frequency

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {R : ℝ}

def tail (μ : Measure ℝ) (R : ℝ) := μ.real {x | R < |x|}

def layer (x r : ℝ) := (Ici |x|).indicator (fun u => 2*u^(-3:ℝ)*x^2) r

lemma layer_measurable : Measurable (Function.uncurry layer) := by
  have he : Function.uncurry layer =
      {p : ℝ × ℝ | |p.1| ≤ p.2}.indicator (fun p => 2*p.2^(-3:ℝ)*p.1^2) := by
    funext p
    simp [Function.uncurry,layer,indicator]
  rw [he]
  exact (show Measurable (fun p : ℝ × ℝ => 2*p.2^(-3:ℝ)*p.1^2) by fun_prop).indicator
    (measurableSet_le (continuous_abs.measurable.comp measurable_fst) measurable_snd)

lemma layer_integrable (hR : 0 < R) (x : ℝ) :
    Integrable (layer x) (volume.restrict (Ici R)) := by
  refine (integrable_indicator_iff measurableSet_Ici).mpr ?_
  rw [IntegrableOn,Measure.restrict_restrict measurableSet_Ici,Ici_inter_Ici]
  have h := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1)
    (lt_max_of_lt_right hR : 0 < max |x| R))
  exact ((integrableOn_Ici_iff_integrableOn_Ioi).mpr h).const_mul 2 |>.mul_const (x^2)

lemma integral_layer (hR : 0 < R) (x : ℝ) :
    (∫ r in Ici R, layer x r) = (max |x| R)^(-2:ℝ)*x^2 := by
  unfold layer
  rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
    Ici_inter_Ici,integral_Ici_eq_integral_Ioi,integral_mul_const,integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) (lt_max_of_lt_right hR)]
  rw [show (-3:ℝ)+1 = -2 by norm_num]
  ring

lemma integral_layer_le (hR : 0 < R) (x : ℝ) :
    (∫ r in Ici R, ‖layer x r‖) ≤ 1 := by
  have he : (∫ r in Ici R, ‖layer x r‖) = ∫ r in Ici R, layer x r := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with r hr
    rw [Real.norm_eq_abs,abs_of_nonneg]
    have hr' := hR.trans_le hr
    unfold layer
    exact indicator_nonneg (fun y h => by
      have : (0:ℝ) ≤ y := (abs_nonneg x).trans h
      positivity) _
  have hp : 0 < max |x| R := lt_max_of_lt_right hR
  rw [he,integral_layer hR,Real.rpow_neg hp.le,
    show (max |x| R)^(2:ℝ) = (max |x| R)^2 by norm_num,
    inv_mul_eq_div,div_le_one (by positivity),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2

lemma layer_prod (μ : Measure ℝ) [IsFiniteMeasure μ] (hR : 0 < R) :
    Integrable (Function.uncurry layer) (μ.prod (volume.restrict (Ici R))) := by
  refine (integrable_prod_iff layer_measurable.aestronglyMeasurable).mpr
    ⟨.of_forall (layer_integrable hR),?_⟩
  refine (integrable_const (1:ℝ)).mono'
    layer_measurable.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact integral_layer_le hR x

lemma layer_second (μ : Measure ℝ) (r : ℝ) :
    (∫ x, layer x r ∂μ) = 2*r^(-3:ℝ)*second μ r := by
  unfold second
  rw [← integral_indicator measurableSet_Icc,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change layer x r = 2*r^(-3:ℝ)*(Icc (-r) r).indicator (fun y => y^2) x
  by_cases h : |x| ≤ r
  · rw [layer,indicator_of_mem (show r ∈ Ici |x| from h),indicator_of_mem (abs_le.mp h)]
  rw [layer,indicator_of_notMem (show r ∉ Ici |x| from h),
    indicator_of_notMem (show x ∉ Icc (-r) r from fun hx => h (abs_le.mpr hx)),mul_zero]

lemma layer_inside (hR : 0 < R) (x : ℝ) :
    (∫ r in Ici R, layer x r) =
      R^(-2:ℝ)*(Icc (-R) R).indicator (fun y => y^2) x +
      {y : ℝ | R < |y|}.indicator (fun _ => (1:ℝ)) x := by
  rw [integral_layer hR]
  by_cases h : |x| ≤ R
  · rw [max_eq_right h,indicator_of_mem (abs_le.mp h),
      indicator_of_notMem (show x ∉ {y : ℝ | R < |y|} from not_lt.mpr h),add_zero]
  have h' := lt_of_not_ge h
  have hp : 0 < |x| := hR.trans h'
  rw [max_eq_left h'.le,indicator_of_notMem (show x ∉ Icc (-R) R from fun hx => h (abs_le.mpr hx)),
    indicator_of_mem (show x ∈ {y : ℝ | R < |y|} from h'),mul_zero,zero_add,
    Real.rpow_neg hp.le,show |x|^(2:ℝ) = |x|^2 by norm_num,← sq_abs x,inv_mul_cancel₀ (by positivity)]

theorem tail_eq (μ : Measure ℝ) [IsFiniteMeasure μ] (hR : 0 < R) :
    IntegrableOn (fun r => 2*r^(-3:ℝ)*second μ r) (Ioi R) ∧
    tail μ R = (∫ r in Ioi R, 2*r^(-3:ℝ)*second μ r) - R^(-2:ℝ)*second μ R := by
  have hi := layer_prod μ hR
  have hm : MeasurableSet {y : ℝ | R < |y|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  constructor
  · apply (integrableOn_Ici_iff_integrableOn_Ioi).mp
    exact hi.integral_prod_right.congr (.of_forall fun r => layer_second μ r)
  have he := integral_integral_swap (f := layer) hi
  simp_rw [layer_inside hR,layer_second μ] at he
  rw [integral_add ((second_integrable μ R).const_mul _)
      ((integrable_const _).indicator hm),integral_const_mul,
    integral_indicator measurableSet_Icc,integral_indicator_const _ hm,smul_eq_mul,mul_one,
    integral_Ici_eq_integral_Ioi] at he
  exact eq_sub_of_add_eq (by rw [add_comm]; exact he)

end Kpz.Profile.Frequency
