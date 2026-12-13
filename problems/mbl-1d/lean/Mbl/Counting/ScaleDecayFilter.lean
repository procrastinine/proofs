module

public import Mbl.Counting.ScaleDecayAngle
public import Mbl.Counting.ScaleDecayFrequency
public import Mbl.Counting.ScaleDecayTrade
public import Mbl.Counting.Escape.RealLaw
public import Mbl.Counting.Escape.Gaussian

/-!
# Resolving small transfers by their characteristic functions

Averaging over the angle replaces the transfer law by the expectation
of 1/(1+X²). On the frequency side the triangular time average gives
the squared phase average. Outside the frequency window of radius
1/√T this factor is at most 4/T.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.ScaleDecay

open MeasureTheory Filter Real
open Mbl.LateTime (phase phase_error mean)
open Mbl.Counting.Escape (sampledReal re_charFun)

variable {T R : ℝ}

/-- Resolvent test of a transfer law, with no density or moment
condition on the measured transfer. -/
def test (ρ : Measure ℝ) := ∫ a, (charFun ρ a).re ∂angle

theorem re_integrable (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    Integrable (fun a => (charFun ρ a).re) angle := by
  refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun a => ?_)
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (norm_charFun_le_one _)

theorem resolvent (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    test ρ = ∫ x, 1/(1+x^2) ∂ρ := by
  have he (a : ℝ) : (charFun ρ (-a)).re = (charFun ρ a).re := by
    simp only [re_charFun, neg_mul, Real.cos_neg]
  unfold test
  rw [angle_even (re_integrable ρ) he]
  simpa only [neg_mul, one_mul, one_pow] using Mbl.Transport.laplace_transform ρ zero_lt_one

theorem transfer_le_test (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (R : ℝ) :
    ρ.real {x | |x| ≤ R} / (1+R^2) ≤ test ρ := by
  have hi : Integrable (fun x : ℝ => 1/(1+x^2)) ρ := by
    have hm : Measurable (fun x : ℝ => 1/(1+x^2)) :=
      measurable_const.div (measurable_const.add (measurable_id.pow_const _))
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1/(1+x^2))]
    exact div_le_self zero_le_one (le_add_of_nonneg_right (sq_nonneg _))
  rw [resolvent, div_eq_mul_one_div, ← smul_eq_mul, ← setIntegral_const]
  refine le_trans (setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn
    (measurableSet_le continuous_abs.measurable measurable_const) ?_)
    (setIntegral_le_integral hi (Eventually.of_forall fun _ => by positivity))
  intro x hx
  exact one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl (by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) (show |x| ≤ R from hx) 2))

/-- The high-frequency part of the kernel has a uniform pointwise bound. -/
theorem kernel_far (hT : 0 < T) {z : ℝ} (hz : 1/√T < |z|) :
    energyKernel T z ≤ 4/T := by
  have hn : 0 < |z| := (by positivity : 0 < 1/√T).trans hz
  have he := phase_error z hT
  rw [ite_eq_right (abs_pos.mp hn), sub_zero] at he
  have hs : (2/|z|)/T ≤ 2/√T := by
    have hh : 2/|z| ≤ 2/(1/√T) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hz.le
    refine (div_le_div_of_nonneg_right hh hT.le).trans_eq ?_
    field_simp
    rw [Real.sq_sqrt hT.le]
  refine (pow_le_pow_left₀ (norm_nonneg _) (he.trans hs) 2).trans_eq ?_
  rw [div_pow, Real.sq_sqrt hT.le]
  norm_num

theorem kernel_bound (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hT : 0 < T) :
    (∫ z, energyKernel T z ∂ρ) ≤ ρ.real {z | |z| ≤ 1/√T} + 4/T := by
  let S := {z : ℝ | |z| ≤ 1/√T}
  have hm : MeasurableSet S := measurableSet_le continuous_abs.measurable measurable_const
  have hi : Integrable (S.indicator (1 : ℝ → ℝ)) ρ := (integrable_const (1:ℝ)).indicator hm
  rw [← integral_indicator_one hm, ← show (∫ _z, 4/T ∂ρ) = 4/T by
    rw [integral_const, probReal_univ, one_smul], ← integral_add hi (integrable_const _)]
  refine integral_mono (integrable_kernel ρ hT) (hi.add (integrable_const _)) fun z => ?_
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz]
    exact (energyKernel_le hT z).trans (le_add_of_nonneg_right (by positivity))
  · rw [Set.indicator_of_notMem hz, zero_add]
    exact kernel_far hT (lt_of_not_ge hz)

variable {μ ν : ℝ → Measure ℝ} [∀ a, IsProbabilityMeasure (μ a)]
    [∀ t, IsProbabilityMeasure (ν t)]

theorem frequency_upper (hm : Measurable μ) (hT : 0 < T) :
    (∫ a, ∫ z, energyKernel T z ∂μ a ∂angle) ≤ low μ (√T) + 4/T := by
  refine (integral_mono_of_nonneg
    (Eventually.of_forall fun a => integral_nonneg (fun _ => energyKernel_nonneg _ _))
    ((integrable_low hm (√T)).add (integrable_const (4/T)))
    (Eventually.of_forall fun a => kernel_bound (μ a) hT)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_low hm _) (integrable_const _), integral_const, probReal_univ,
    one_smul, low]

variable (hc : ∀ t a : ℝ, (charFun (ν t) a).re = (charFun (μ a) t).re)

include hc

private lemma angular_product (hT : 0 < T) :
    Integrable (Function.uncurry (fun t a => 2*(T-t)/T^2 * (charFun (μ a) t).re))
      ((volume.restrict (Set.Ioc 0 T)).prod angle) := by
  have hw : Continuous (fun t : ℝ => 2*(T-t)/T^2) := by fun_prop
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
    (hw.intervalIntegrable (μ := volume) 0 T)
  refine (Integrable.comp_fst hi angle).mono ?_ (Eventually.of_forall fun ⟨t,a⟩ => ?_)
  · refine (measurable_uncurry_of_continuous_of_measurable (fun a => hw.mul ?_)
      (fun t => measurable_const.mul ?_)).aestronglyMeasurable
    · exact Complex.continuous_re.comp continuous_charFun
    · simp only [← hc]
      exact (Complex.continuous_re.comp continuous_charFun).measurable
  · simp only [Function.uncurry, norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (norm_charFun_le_one _)

theorem test_integrable (hT : 0 < T) :
    IntervalIntegrable (fun t => 2*(T-t)/T^2 * test (ν t)) volume 0 T := by
  simp_rw [test, hc, ← integral_const_mul]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
    (angular_product hc hT).integral_prod_left

theorem test_frequency (hT : 0 < T) :
    triangular (fun t => test (ν t)) T = ∫ a, ∫ z, energyKernel T z ∂μ a ∂angle := by
  simp_rw [← kernel_integral _ hT, test, hc, triangular,
    intervalIntegral.integral_of_le hT.le, ← integral_const_mul]
  exact integral_integral_swap (angular_product hc hT)

theorem filter_lower (hT : 0 < T) (R : ℝ) :
    sampledReal ν T R / (1+R^2) ≤ ∫ a, ∫ z, energyKernel T z ∂μ a ∂angle := by
  rw [← test_frequency hc hT, sampledReal, triangular, triangular,
    ← intervalIntegral.integral_div]
  simp only [intervalIntegral.integral_of_le hT.le]
  refine integral_mono_of_nonneg ?_
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp (test_integrable hc hT)) ?_
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    exact div_nonneg (mul_nonneg (div_nonneg (mul_nonneg (by norm_num)
      (sub_nonneg.mpr ht.2)) (sq_nonneg _)) measureReal_nonneg) (by positivity)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (transfer_le_test (ν t) R)
      (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2)) (sq_nonneg _))

/-- A single low-frequency estimate bounds the probability of every
bounded transfer range, even for measures with atoms. -/
theorem filter_bound (hm : Measurable μ) (hT : 0 < T) (R : ℝ) :
    sampledReal ν T R ≤ (1+R^2) * (low μ (√T) + 4/T) := by
  rw [mul_comm, ← div_le_iff₀ (by positivity)]
  exact (filter_lower hc hT R).trans (frequency_upper hm hT)

end Mbl.Counting.ScaleDecay
