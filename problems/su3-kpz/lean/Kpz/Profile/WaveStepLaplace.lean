module

public import Kpz.Profile.WaveStepSign
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Integrating the sine transform against powers

A nonnegative kernel with a prescribed integral in the second variable
allows Fubini against a signed test. The Laplace kernel gives the
power-law identity used to compute the slope at zero.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal ContDiff

namespace Kpz.Profile.Step
namespace Sine

variable {z a r b t T : ℝ}

lemma transfer {K : ℝ → ℝ → ℝ} {f m : ℝ → ℝ}
    (hk : Measurable (Function.uncurry K)) (hf : Measurable f)
    (hn : ∀ x y : ℝ, 0 < x → 0 < y → 0 ≤ K x y)
    (hm : ∀ x : ℝ, 0 < x → 0 < m x)
    (he : ∀ x : ℝ, 0 < x → (∫ y in Ioi 0, K x y) = m x)
    (hi : IntegrableOn (fun x => f x * m x) (Ioi 0)) :
    (∫ y in Ioi 0, ∫ x in Ioi 0, f x * K x y) =
      (∫ x in Ioi 0, f x * m x) := by
  let ρ := volume.restrict (Ioi (0:ℝ))
  let L (x y : ℝ) := f x * K x y
  have hl : Measurable (Function.uncurry L) :=
    (hf.comp measurable_fst).mul hk
  have hu : Integrable (Function.uncurry L) (ρ.prod ρ) := by
    rw [integrable_prod_iff hl.aestronglyMeasurable]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have h : Integrable (K x) ρ :=
        Integrable.of_integral_ne_zero (by unfold ρ; rw [he x hx]; exact (hm x hx).ne')
      exact h.const_mul (f x)
    refine hi.norm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change ‖f x*m x‖ = ∫ y in Ioi 0, ‖f x*K x y‖
    rw [norm_mul,Real.norm_eq_abs (m x),abs_of_pos (hm x hx),
      ← he x hx,← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy => by
      rw [norm_mul,Real.norm_eq_abs (K x y),abs_of_nonneg (hn x y hx hy)]
  change (∫ y, ∫ x, L x y ∂ρ ∂ρ) = _
  rw [← integral_integral_swap hu]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by
    change (∫ y in Ioi 0, f x * K x y) = _
    rw [integral_const_mul,he x hx]

lemma laplace {f : ℝ → ℝ} (ha : 0 < a) (hf : Measurable f)
    (hi : IntegrableOn (fun x => f x * x^(-a)) (Ioi 0)) :
    (∫ y in Ioi 0, y^(a-1) * ∫ x in Ioi 0, f x * exp (-(x*y))) =
      (∫ x in Ioi 0, f x * x^(-a)) * Gamma a := by
  let K (x y : ℝ) := y^(a-1) * exp (-(x*y))
  let m (x : ℝ) := x^(-a) * Gamma a
  have hg := Gamma_pos_of_pos ha
  have he (x : ℝ) (hx : 0 < x) : (∫ y in Ioi 0, K x y) = m x := by
    unfold K m
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hx,one_div,
      Real.inv_rpow hx.le,Real.rpow_neg hx.le]
  have hm : IntegrableOn (fun x => f x * m x) (Ioi 0) := by
    simpa [m,mul_assoc,IntegrableOn] using hi.mul_const (Gamma a)
  have hs := transfer (K := K) (m := m) (by unfold Function.uncurry K; fun_prop) hf
    (by intros; unfold K; positivity) (by intros; unfold m; positivity) he hm
  rw [← integral_mul_const]
  refine Eq.trans ?_ (hs.trans ?_)
  · refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by unfold K; ring
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by unfold m; ring

lemma laplace_sin (ha : 0 < a) :
    (∫ x in Ioi 0, sin x * exp (-(x*a))) = 1/(1+a^2) := by
  let c : ℂ := -(a:ℂ) + Complex.I
  have hc : c.re < 0 := by simp [c,ha]
  have he := integral_im (integrableOn_exp_mul_complex_Ioi hc 0)
  rw [integral_exp_mul_complex_Ioi hc] at he
  refine Eq.trans ?_ (he.trans ?_)
  · refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    rw [RCLike.im_to_complex,Complex.exp_im]
    simp [c,mul_comm]
  rw [RCLike.im_to_complex]
  simp [c,Complex.normSq_apply,sq,add_comm,neg_div]

lemma laplace_exp (ha : 0 < a) :
    (∫ x in Ioi 0, exp (-x) * exp (-(x*a))) = 1/(1+a) := by
  have he : (∫ x in Ioi 0, exp (-x) * exp (-(x*a))) =
      ∫ x in Ioi 0, exp ((-(1+a))*x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by
      rw [← Real.exp_add]
      congr 1
      ring
  rw [he,integral_exp_mul_Ioi (by linarith),mul_zero,exp_zero,neg_div_neg_eq]

lemma beta (ha : 0 < a) (hb : a < 1) :
    (∫ y in Ioi 0, y^(a-1) * (1/(1+y))) = Gamma (1-a) * Gamma a := by
  have hi := Real.GammaIntegral_convergent (sub_pos.mpr hb)
  rw [show 1-a-1 = -a by ring] at hi
  rw [Real.Gamma_eq_integral (sub_pos.mpr hb),show 1-a-1 = -a by ring,
    ← laplace ha (by fun_prop) hi]
  exact setIntegral_congr_fun measurableSet_Ioi fun y hy => by rw [laplace_exp hy]

lemma sine_power_integrable :
    IntegrableOn (fun x => sin x * x^(-(4/3):ℝ)) (Ioi 0) := by
  have h₁ : IntegrableOn (fun x : ℝ => x^(-(1/3):ℝ)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  have h₂ := integrableOn_Ioi_rpow_of_lt (by norm_num : -(4/3:ℝ) < -1)
    (by norm_num : (0:ℝ) < 1)
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 from zero_le_one)]
  apply IntegrableOn.union
  · refine h₁.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h := hx.1
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < x^(-(4/3):ℝ)),
      show -(1/3:ℝ) = 1 + -(4/3) by ring,Real.rpow_add h,Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (abs_sin_le_abs.trans_eq (abs_of_pos h)) (by positivity)
  refine h₂.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have h := zero_lt_one.trans (mem_Ioi.mp hx)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < x^(-(4/3):ℝ))]
  exact mul_le_of_le_one_left (by positivity) (abs_sin_le_one _)

private lemma beta_square :
    (∫ y in Ioi 0, y^((4/3:ℝ)-1) * (1/(1+y^2))) =
      Gamma (1/3) * Gamma (2/3) / 2 := by
  have he := beta (by norm_num : (0:ℝ)<2/3) (by norm_num)
  rw [show (1:ℝ)-2/3 = 1/3 by norm_num,
    ← integral_comp_rpow_Ioi_of_pos (by norm_num : (0:ℝ)<2)] at he
  rw [← he,← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have h : 0 < y := hy
  rw [smul_eq_mul,← Real.rpow_mul h.le,Real.rpow_two,
    show (4/3:ℝ)-1 = 2-1+2*(2/3-1) by norm_num,Real.rpow_add h]
  ring

theorem sine_power :
    (∫ x in Ioi 0, sin x * x^(-(4/3):ℝ)) = (3/2)*Gamma (2/3) := by
  have he := laplace (by norm_num : (0:ℝ) < 4/3) continuous_sin.measurable sine_power_integrable
  have hs : (∫ y in Ioi 0, y^((4/3:ℝ)-1) * ∫ x in Ioi 0, sin x * exp (-(x*y))) =
      (∫ y in Ioi 0, y^((4/3:ℝ)-1) * (1/(1+y^2))) :=
    setIntegral_congr_fun measurableSet_Ioi fun y hy => by rw [laplace_sin hy]
  rw [hs,beta_square,show (4/3:ℝ) = 1/3+1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1/3:ℝ) ≠ 0)] at he
  rw [show (4/3:ℝ) = 1/3+1 by norm_num]
  apply mul_right_cancel₀ (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ)<1/3)).ne'
  linarith

end Sine
end Kpz.Profile.Step
