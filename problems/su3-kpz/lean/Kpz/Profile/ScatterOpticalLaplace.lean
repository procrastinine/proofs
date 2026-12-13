import Kpz.Profile.ScatterOpticalRow

/-!
# A positive integral for the square root

The difference of the two exponentials cancels the singularity at
zero. Integrating first with respect to the rate reduces the identity
to the Gamma integral of order one half.
-/

noncomputable section
open Matrix Real MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Kpz.Profile.Optical

def laplaceWeight (v : ℝ) := Real.exp (-v)*v^(-3/2:ℝ)

lemma laplace_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ laplaceWeight v := by
  unfold laplaceWeight
  positivity

lemma laplace_moment {p : ℝ} (hp : 1/2 < p) :
    (∫ v in Ioi 0, laplaceWeight v*v^p) = Real.Gamma (p-1/2) := by
  rw [Real.Gamma_eq_integral (by linarith : 0 < p-1/2)]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
  rw [laplaceWeight,mul_assoc,←Real.rpow_add (show 0 < v from hv)]
  congr 2
  ring

private def poissonIntegrand (v x : ℝ) := v^((1/2:ℝ)-1)*Real.exp (-(x*v))

private lemma poisson_integrable (a : ℝ) :
    Integrable (Function.uncurry poissonIntegrand)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 1 a))) := by
  have hi := Real.GammaIntegral_convergent (by norm_num : (0:ℝ)<1/2)
  apply (Integrable.comp_fst hi (volume.restrict (Ioc 1 a))).mono'
  · apply Measurable.aestronglyMeasurable
    unfold Function.uncurry poissonIntegrand
    fun_prop
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
  have hv : 0 < p.1 := hp.1
  have hx : 1 < p.2 := hp.2.1
  simp only [Function.uncurry,poissonIntegrand]
  rw [Real.norm_of_nonneg (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)

private lemma poisson_inner {a v : ℝ} (ha : 1 ≤ a) (hv : 0 < v) :
    (∫ x in Ioc 1 a, poissonIntegrand v x) =
      laplaceWeight v * (1-Real.exp (-((a-1)*v))) := by
  unfold poissonIntegrand
  have he : (∫ x in Ioc 1 a, Real.exp (-(x*v))) =
      (-v)⁻¹ * (Real.exp (-(a*v)) - Real.exp (-v)) := by
    rw [←intervalIntegral.integral_of_le ha]
    simp_rw [←mul_neg]
    rw [intervalIntegral.integral_comp_mul_right Real.exp (neg_ne_zero.mpr hv.ne'),
      integral_exp,one_mul,smul_eq_mul]
  rw [integral_const_mul,he,laplaceWeight,
    show (-3/2:ℝ) = (1/2-1)-1 by norm_num,Real.rpow_sub_one hv.ne' ((1/2:ℝ)-1)]
  have hl : Real.exp (-(a*v)) = Real.exp (-v)*Real.exp (-((a-1)*v)) := by
    rw [←Real.exp_add]
    ring_nf
  rw [hl]
  field_simp
  ring

private lemma poisson_outer {x : ℝ} (hx : 0 < x) :
    (∫ v in Ioi 0, poissonIntegrand v x) =
      x^(-1/2:ℝ) * √Real.pi := by
  unfold poissonIntegrand
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ)<1/2) hx,
    Real.Gamma_one_half_eq,one_div,←Real.rpow_neg_eq_inv_rpow,neg_div]

lemma laplace_sqrt {a : ℝ} (ha : 1 ≤ a) :
    (∫ v in Ioi 0, laplaceWeight v * (1-Real.exp (-((a-1)*v)))) =
      2*√Real.pi*(√a-1) := by
  calc
    _ = ∫ v in Ioi 0, ∫ x in Ioc 1 a, poissonIntegrand v x :=
      setIntegral_congr_fun measurableSet_Ioi fun _ hv => (poisson_inner ha hv).symm
    _ = ∫ x in Ioc 1 a, ∫ v in Ioi 0, poissonIntegrand v x :=
      integral_integral_swap (poisson_integrable a)
    _ = ∫ x in Ioc 1 a, x^(-1/2:ℝ)*√Real.pi :=
      setIntegral_congr_fun measurableSet_Ioc fun _ hx => poisson_outer (zero_lt_one.trans hx.1)
    _ = _ := by
      rw [integral_mul_const,←intervalIntegral.integral_of_le ha,
        integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -1/2)),
        show (-1/2:ℝ)+1 = 1/2 by norm_num,←Real.sqrt_eq_rpow,Real.one_rpow]
      ring

end Kpz.Profile.Optical
