import Kpz.Profile.ScatterMomentPowers

/-!
# Recovering fractional moments from the square-root test

After subtracting one, the test is nonnegative. Its Mellin integral
can be computed by interchanging the two integrations. A lower
bound at small scales then controls the approach to the critical
moment, and a linear lower bound at large scales keeps the estimate
effective near the first moment.
-/

noncomputable section
open Real Set MeasureTheory
namespace Kpz.Profile.Optical
open Kpz.Transport

variable {μ : ProbabilityMeasure ℝ} {p : ℝ}

def squareResponse (μ : ProbabilityMeasure ℝ) (t : ℝ) :=
  (∫ x, √(1+t^2*x^2) ∂μ)-1

theorem square_mellin (hp : 1 < p) (hp' : p < 2)
    (hi : Integrable abs (μ : Measure ℝ))
    (hi' : Integrable (fun x => |x|^p) (μ : Measure ℝ)) :
    IntegrableOn (fun t => squareResponse μ t * weight p t) (Ioi 0) ∧
    (∫ t in Ioi (0:ℝ), squareResponse μ t * weight p t) = freqMoment μ p*rootNormalizer p := by
  let f (x t : ℝ) := (√(1+t^2*x^2)-1)*weight p t
  let σ := volume.restrict (Ioi (0:ℝ))
  have hn (x t : ℝ) : 0 ≤ f x t := by
    refine mul_nonneg (sub_nonneg.mpr ?_) (weight_nonneg _ _)
    rw [Real.le_sqrt (by positivity) (by positivity),one_pow]
    exact le_add_of_nonneg_right (by positivity)
  have hf (t : ℝ) : (∫ x, f x t ∂μ) = squareResponse μ t * weight p t := by
    unfold f squareResponse
    rw [integral_mul_const,integral_sub (Frequency.sqrt_integrable hi t) (integrable_const _),
      integral_const,probReal_univ,one_smul]
  have he (x : ℝ) : (∫ t, f x t ∂σ) = |x|^p*rootNormalizer p := (root_dilate hp hp' x).2
  have h : Integrable (Function.uncurry f) ((μ : Measure ℝ).prod σ) := by
    apply (integrable_prod_iff (by dsimp only [Function.uncurry,f,weight]; fun_prop)).mpr
    refine ⟨ae_of_all _ (fun x => (root_dilate hp hp' x).1), (hi'.mul_const (rootNormalizer p)).congr ?_⟩
    exact ae_of_all _ fun x => by
      simp only [Function.uncurry,Real.norm_of_nonneg (hn _ _)]
      exact (he x).symm
  constructor
  · simpa only [Function.uncurry,hf,IntegrableOn] using h.integral_prod_right
  change (∫ t, squareResponse μ t * weight p t ∂σ) = _
  simp_rw [←hf]
  rw [← integral_integral_swap h]
  simp_rw [he,integral_mul_const]
  rfl

lemma lower_square_tail (hi : Integrable abs (μ : Measure ℝ)) {t : ℝ} (ht : 0 < t) :
    t*freqMoment μ 1-1 ≤ squareResponse μ t := by
  rw [squareResponse,Frequency.sqrt_integral hi,abs_of_pos ht]
  exact sub_le_sub (le_add_of_nonneg_right
    (integral_nonneg (fun x => (Frequency.sqrt_bounds t x).1))) le_rfl

def squareLower (p : ℝ) :=
  3/5*(1/(4/3-p) - (1/4)*(1/(8/3-p))) + (13/20)*(1/(p-1)) - 1/p

theorem moment_test (hp : 1 < p) (hp' : p < 4/3)
    (hi : Integrable abs (μ : Measure ℝ))
    (hi' : Integrable (fun x => |x|^p) (μ : Measure ℝ))
    (h1 : 13/20 ≤ freqMoment μ 1)
    (htest : ∀ t : ℝ, 0 < t → 3/5*t^(4/3:ℝ)/(1+t^(4/3:ℝ)/4) ≤ squareResponse μ t) :
    squareLower p ≤ freqMoment μ p*rootNormalizer p := by
  have hp₀ := zero_lt_one.trans hp
  obtain ⟨hi₀,he⟩ := square_mellin hp (by linarith) hi hi'
  have ha := power_near hp'
  have hb := power_near (show p < 8/3 by linarith)
  have hc := power_far hp
  have hd := power_far hp₀
  let X := fun t => 3/5*(powerKernel p (4/3) t - (1/4)*powerKernel p (8/3) t)
  let Y := fun t => (13/20)*powerKernel p 1 t - powerKernel p 0 t
  have hX : IntegrableOn X (Ioc 0 1) := (ha.1.fun_sub (hb.1.const_mul _)).const_mul _
  have hY : IntegrableOn Y (Ioi 1) := (hc.1.const_mul (13/20:ℝ)).sub hd.1
  have hs := hi₀.mono_set (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have hl := hi₀.mono_set (Ioi_subset_Ioi zero_le_one)
  rw [←he,←Ioc_union_Ioi_eq_Ioi zero_le_one,setIntegral_union
    (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hs hl]
  have h₁ : ∀ᵐ t ∂volume.restrict (Ioc 0 1), X t ≤ squareResponse μ t * weight p t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hh : t^(8/3:ℝ) = (t^(4/3:ℝ))^2 := by
      rw [←Real.rpow_mul_natCast ht.1.le];norm_num
    dsimp only [X,powerKernel]
    rw [hh,←mul_assoc (1/4:ℝ),← sub_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (weight_nonneg _ _)
    refine le_trans ?_ (htest t ht.1)
    have hn := Real.rpow_pos_of_pos ht.1 (4/3)
    rw [le_div_iff₀ (by positivity)]
    have hq : 0 ≤ (t^(4/3:ℝ))^3 := by positivity
    linear_combination 3/80*hq
  have h₂ : ∀ᵐ t ∂volume.restrict (Ioi 1), Y t ≤ squareResponse μ t * weight p t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := zero_lt_one.trans ht
    dsimp only [Y,powerKernel]
    rw [Real.rpow_zero,Real.rpow_one,←mul_assoc,←sub_mul]
    refine mul_le_mul_of_nonneg_right ((sub_le_sub ?_ le_rfl).trans (lower_square_tail hi ht'))
      (weight_nonneg _ _)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h1 ht'.le
  refine le_trans (le_of_eq ?_) (add_le_add (integral_mono_ae hX hs h₁) (integral_mono_ae hY hl h₂))
  unfold X Y squareLower
  rw [integral_const_mul,integral_sub ha.1 (hb.1.const_mul _),integral_const_mul,ha.2,hb.2,
    integral_sub (hc.1.const_mul _) hd.1,integral_const_mul,hc.2,hd.2,sub_zero]
  ring

end Kpz.Profile.Optical
