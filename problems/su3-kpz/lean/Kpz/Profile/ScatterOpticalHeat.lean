import Kpz.Profile.ScatterOpticalGaussian
import Kpz.Profile.ScatterOpticalLaplace

/-!
# Gaussian subordination of the current transform

A positive integral of the second-moment kernels gives the smooth
weight in the row inequality. The same integral on a power function
is a product of two Gamma values.
-/

noncomputable section
open Matrix Real MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Kpz.Profile.Optical.Heat
open Kpz.Transport Kpz.ZeroMomentum

def measure : Measure (ℝ × ℝ) := (volume.restrict (Ioi 0)).prod gaussian

instance : SigmaFinite measure := by unfold measure; infer_instance

def time (p : ℝ × ℝ) : ℝ := 2*√p.1*p.2

def weight (p : ℝ × ℝ) : ℝ := laplaceWeight p.1

lemma time_measurable : Measurable time := by unfold time; fun_prop

lemma weight_measurable : Measurable weight := by unfold weight laplaceWeight; fun_prop

def coefficient (s : ℝ) : ℝ :=
  2^s * Real.Gamma (s/2-1/2) * ((√Real.pi)⁻¹ * Real.Gamma ((s+1)/2))

lemma coefficient_pos {s : ℝ} (hs : 1 < s) : 0 < coefficient s := by
  have h₁ := Real.Gamma_pos_of_pos (by linarith : 0 < s/2-1/2)
  have h₂ := Real.Gamma_pos_of_pos (by linarith : 0 < (s+1)/2)
  unfold coefficient
  positivity

private lemma factorize {s : ℝ} :
    (fun p => weight p * |time p|^s) =ᵐ[measure]
    (fun p => 2^s * (laplaceWeight p.1*p.1^(s/2)) * |p.2|^s) := by
  have hv : ∀ᵐ p ∂measure, 0 < p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hv] with p hp
  rw [weight,time,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*√p.1),
    Real.mul_rpow (by positivity) (abs_nonneg _),Real.mul_rpow (by positivity) (by positivity),
    Real.sqrt_eq_rpow,←Real.rpow_mul hp.le,show (1/2:ℝ)*s = s/2 by ring]
  ring

lemma moment {s : ℝ} (hs : 1 < s) :
    (∫ p, weight p * |time p|^s ∂measure) = coefficient s := by
  rw [integral_congr_ae factorize,measure,
    integral_prod_mul (fun v => 2^s*(laplaceWeight v*v^(s/2))) (fun z => |z|^s),
    integral_const_mul,laplace_moment (by linarith),gaussian_moment (by linarith)]
  rfl

lemma integrable {s : ℝ} (hs : 1 < s) :
    Integrable (fun p => weight p * |time p|^s) measure := by
  by_contra hi
  have he := moment hs
  rw [integral_undef hi] at he
  exact (coefficient_pos hs).ne he

lemma kernel_integrable (y : ℝ) :
    Integrable (fun p => weight p * kernT (time p) y) measure := by
  have hi := (integrable (by norm_num : (1:ℝ)<2)).abs
  refine hi.mono' ?_ (ae_of_all _ fun p => ?_)
  · apply Measurable.aestronglyMeasurable
    apply weight_measurable.mul
    unfold time kernT
    split <;> fun_prop
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (kernT_nonneg _ _),Real.rpow_two,sq_abs,
    abs_mul,abs_of_nonneg (sq_nonneg (time p))]
  exact mul_le_mul_of_nonneg_left (kernT_le _ _) (abs_nonneg _)

lemma kernel_value (y : ℝ) :
    (∫ p, weight p*kernT (time p) y ∂measure) = 4*√Real.pi * smoothInv 1 y := by
  have hi := kernel_integrable y
  rw [measure] at hi ⊢
  rw [integral_prod _ hi]
  have he : (∫ v in Ioi 0, ∫ z, weight (v,z)*kernT (time (v,z)) y ∂gaussian) =
      ∫ v in Ioi 0, laplaceWeight v*
        (if y=0 then 2*v else 2*(1-Real.exp (-(y^2*v)))/y^2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    change (∫ z, laplaceWeight v * kernT (2*√v*z) y ∂gaussian) = _
    rw [integral_const_mul,gaussian_kernel (le_of_lt hv)]
  rw [he]
  by_cases hy : y=0
  · have h := laplace_moment (by norm_num : (1/2:ℝ) < 1)
    simp only [Real.rpow_one,show (1:ℝ)-1/2=1/2 by norm_num,Real.Gamma_one_half_eq] at h
    simp only [hy,↓reduceIte]
    simp_rw [mul_left_comm (laplaceWeight _) (2:ℝ)]
    rw [integral_const_mul,h,smoothInv]
    norm_num
    ring
  simp only [ite_eq_right hy]
  have h := laplace_sqrt (by nlinarith : 1 ≤ 1+y^2)
  rw [add_sub_cancel_left] at h
  simp_rw [←mul_div_assoc,mul_left_comm (laplaceWeight _) (2:ℝ)]
  rw [integral_div,integral_const_mul,h,smoothInv,one_pow]
  have hh := Real.sq_sqrt (show 0 ≤ 1+y^2 by positivity)
  field_simp
  linarith

lemma product_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (Function.uncurry fun p y => weight p * kernT (time p) y) (measure.prod μ) := by
  have hi := (integrable (by norm_num : (1:ℝ)<2)).abs
  refine (hi.comp_fst μ).mono' ?_ (ae_of_all _ fun p => ?_)
  · apply Measurable.aestronglyMeasurable
    unfold Function.uncurry
    apply (weight_measurable.comp measurable_fst).mul
    unfold kernT
    exact Measurable.ite (measurable_snd (measurableSet_singleton 0))
      (by unfold time; fun_prop) (by unfold time; fun_prop)
  simp only [Function.uncurry,Real.norm_eq_abs,abs_mul,Real.rpow_two,sq_abs,
    abs_of_nonneg (kernT_nonneg _ _),abs_of_nonneg (sq_nonneg (time p.1))]
  exact mul_le_mul_of_nonneg_left (kernT_le _ _) (abs_nonneg _)

lemma representation (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∫ p, weight p * (∫ y, kernT (time p) y ∂μ) ∂measure) =
      4*√Real.pi * (∫ y, smoothInv 1 y ∂μ) := by
  have h := integral_integral_swap (product_integrable μ)
  simp_rw [kernel_value,integral_const_mul] at h
  exact h

lemma weighted_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun p => weight p * (∫ y, kernT (time p) y ∂μ)) measure := by
  simpa only [Function.uncurry,integral_const_mul] using
    (product_integrable μ).integral_prod_left

end Kpz.Profile.Optical.Heat
