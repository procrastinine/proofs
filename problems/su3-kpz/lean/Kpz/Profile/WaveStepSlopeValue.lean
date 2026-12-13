module

public import Kpz.Profile.WaveStepLaplace

/-!
# The coefficient in the linear term at the origin

Opening the sine integral and reversing the order of integration
reduces the limiting branch integral to an absolutely convergent
sine moment. This determines the coefficient without an Abel cutoff.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal ContDiff

namespace Kpz.Profile.Step
namespace Sine

variable {z a r b t T : ℝ}

private def triangular (x y : ℝ) := if x < y^3 then weight 0 y else 0

private def marginal (x : ℝ) := mass 0 (x^(1/3:ℝ))

private lemma marginal_pos {x : ℝ} (hx : 0 < x) : 0 < marginal x := by
  unfold marginal mass
  positivity

private lemma triangular_integral {x : ℝ} (hx : 0 < x) :
    (∫ y in Ioi 0, triangular x y) = marginal x := by
  have h : 0 < x^(1/3:ℝ) := by positivity
  have he : (∫ y in Ioi 0, triangular x y) =
      ∫ y in Ioi 0, (Ioi (x^(1/3:ℝ))).indicator (weight 0) y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy' : 0 < y := hy
    have h₁ : x < y^3 ↔ x^(1/3:ℝ) < y := by
      rw [← Real.rpow_lt_rpow_iff hx.le (by positivity : 0 ≤ y^3)
        (by norm_num : (0:ℝ)<1/3),← Real.rpow_natCast_mul hy'.le]
      norm_num
    simp only [triangular,Set.indicator,mem_Ioi,h₁]
  rw [he,setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,max_eq_right h.le,marginal,
    weight_integral (by positivity)]

private lemma triangular_sinc {y : ℝ} (hy : 0 < y) :
    (∫ x in Ioi 0, sinc x * triangular x y) = weighted 1 0 y := by
  have he : (fun x => sinc x * triangular x y) =
      (Iio (y^3)).indicator (fun x => weight 0 y * sinc x) := by
    ext x
    by_cases h : x < y^3 <;> simp [triangular,h,mul_comm]
  rw [he,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,← integral_Ioc_eq_integral_Ioo,
    integral_const_mul,weighted,sineIntegral,arg,show 1*y^2*(y+0) = y^3 by ring,
    intervalIntegral.integral_of_le (by positivity)]

private lemma marginal_sinc {x : ℝ} (hx : 0 < x) :
    sinc x * marginal x = 2/9 * (sin x * x^(-(4/3):ℝ)) := by
  rw [sinc_of_ne_zero hx.ne',marginal,mass,Real.rpow_neg hx.le,
    show (4/3:ℝ) = 1+1/3 by norm_num,Real.rpow_add hx,Real.rpow_one]
  field_simp
  ring

theorem total_value : total 1 0 0 = Gamma (2/3)/3 := by
  have hi : IntegrableOn (fun x => sinc x * marginal x) (Ioi 0) :=
    IntegrableOn.congr_fun (sine_power_integrable.const_mul (2/9:ℝ))
      (fun _ hx => (marginal_sinc hx).symm) measurableSet_Ioi
  have hk : Measurable (Function.uncurry triangular) :=
    Measurable.ite (measurableSet_lt measurable_fst (measurable_snd.pow_const (3:ℕ)))
      (show Measurable (fun p : ℝ × ℝ => weight 0 p.2) by unfold weight; fun_prop)
      measurable_const
  have hn (x y : ℝ) (_ : 0 < x) (_ : 0 < y) : 0 ≤ triangular x y := by
    unfold triangular
    split <;> [exact weight_nonneg _ _; exact le_rfl]
  have h := transfer hk continuous_sinc.measurable hn (fun _ => marginal_pos)
    (fun _ => triangular_integral) hi
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi
    (fun _ hy => (triangular_sinc hy).symm)) (h.trans ?_)
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ hx => marginal_sinc hx),
    integral_const_mul,sine_power]
  ring

end Sine
end Kpz.Profile.Step
