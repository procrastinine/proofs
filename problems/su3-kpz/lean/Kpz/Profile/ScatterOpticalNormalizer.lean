import Kpz.Profile.ScatterOpticalSmooth
import Kpz.Profile.ScatterOpticalMeasure

/-!
# Normalization of the smooth optical test

The current density has infinite total mass. Its integral against the
smooth test is finite, as one sees by integrating the positive heat
kernels in the opposite order. This identifies the constant in the
lower bound for the optical spectrum.
-/

noncomputable section
open Matrix Real MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Kpz.Profile.Optical
open Kpz.Transport Kpz.ZeroMomentum

def smoothNormalizer : ℝ := ∫ y : ℝ, |y|^(-1/3:ℝ)/(1+√(1+y^2))

set_option maxHeartbeats 500000 in
private lemma smooth_limit_value {G : ℝ → ℝ} (hg : 0 < G 0) :
    (∫ y, smoothInv 1 y ∂limitMeasure G) = normalizer * G 0 := by
  let : SFinite (limitMeasure G) := by unfold limitMeasure; infer_instance
  let f := fun p y => Heat.weight p * kernT (Heat.time p) y
  have hm : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f
    apply (Heat.weight_measurable.comp measurable_fst).mul
    unfold kernT
    exact Measurable.ite (measurable_snd (measurableSet_singleton 0))
      (by unfold Heat.time; fun_prop) (by unfold Heat.time; fun_prop)
  have hq := Heat.integrable (by norm_num : (1:ℝ)<4/3)
  have hi : Integrable (Function.uncurry f) (Heat.measure.prod (limitMeasure G)) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨.of_forall fun p => (limit_kernel hg (Heat.time p)).1.const_mul (Heat.weight p),
      (hq.abs.const_mul (2*G 0)).congr (.of_forall fun p => ?_)⟩
    simp only [Function.uncurry,f,norm_mul,Real.norm_of_nonneg (kernT_nonneg _ _),
      integral_const_mul,(limit_kernel hg _).2,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    ring
  have he := integral_integral_swap hi
  simp only [f,Heat.kernel_value,integral_const_mul,(limit_kernel hg _).2] at he
  apply mul_left_cancel₀ (show 4*√π ≠ 0 by positivity)
  rw [←he,heat_normalization]
  simp_rw [mul_left_comm (Heat.weight _) (2*G 0)]
  rw [integral_const_mul,Heat.moment (by norm_num : (1:ℝ)<4/3)]

theorem smoothNormalizer_eq :
    smoothNormalizer = 2 * momentNormalizer (4/3) * normalizer := by
  have ha := momentNormalizer_pos (by norm_num : (0:ℝ)<4/3) (by norm_num)
  let G : ℝ → ℝ := fun _ => 2 * momentNormalizer (4/3)
  have hg : 0 < G 0 := by unfold G; positivity
  have he := smooth_limit_value hg
  have hc : coefficient G = 1 := div_self hg.ne'
  rw [limitMeasure,hc,integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)] at he
  simp only [one_mul,smul_eq_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
    smoothInv,one_pow,← div_eq_mul_inv] at he
  unfold G at he
  rw [mul_comm] at he
  exact he

lemma smoothNormalizer_pos : 0 < smoothNormalizer := by
  rw [smoothNormalizer_eq]
  exact mul_pos (mul_pos (by norm_num) (momentNormalizer_pos (by norm_num)
    (by norm_num))) normalizer_pos

lemma smoothNormalizer_integrable :
    Integrable (fun y : ℝ => |y|^(-1/3:ℝ)/(1+√(1+y^2))) := by
  by_contra h
  exact smoothNormalizer_pos.ne' (integral_undef h)

end Kpz.Profile.Optical
