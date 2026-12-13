import Kpz.Profile.ScatterOpticalRow

/-!
# The Gaussian integral for the smooth frequency weight

Use a centered Gaussian of variance one half, so that the cosine
transform at frequency twice the square root of v is exp(−v).
We will integrate its dilations against a second positive weight.
-/
noncomputable section
open Matrix Real MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace Kpz.Profile.Optical
open Kpz.Fibre Kpz.Rows Kpz.Setting Kpz.Transport Kpz.ZeroMomentum

def gaussian : Measure ℝ := gaussianReal 0 (1/2)

instance : IsProbabilityMeasure gaussian := by unfold gaussian; infer_instance

private lemma gaussian_density (x : ℝ) :
    gaussianPDFReal 0 (1/2) x = (√Real.pi)⁻¹ * Real.exp (-(x^2)) := by
  rw [gaussianPDFReal]
  norm_num
  ring_nf
  field_simp

/-- Absolute moments of the Gaussian in this normalization. -/
lemma gaussian_moment {p : ℝ} (hp : -1 < p) :
    (∫ z : ℝ, |z|^p ∂gaussian) = (√Real.pi)⁻¹ * Real.Gamma ((p+1)/2) := by
  rw [gaussian,integral_gaussianReal_eq_integral_smul (by norm_num : (1/2:ℝ≥0) ≠ 0)]
  simp only [gaussian_density,smul_eq_mul,mul_assoc]
  rw [integral_const_mul]
  congr 1
  have he (x : ℝ) : Real.exp (-(x^2))*|x|^p = Real.exp (-(|x|^2))*|x|^p := by rw [sq_abs]
  simp_rw [he]
  rw [integral_comp_abs (f := fun x => Real.exp (-(x^2))*x^p),
    Real.Gamma_eq_integral (by linarith : 0 < (p+1)/2),
    ←integral_comp_rpow_Ioi_of_pos (g := fun x => Real.exp (-x)*x^((p+1)/2-1)) (by norm_num : (0:ℝ)<2),←integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := hx
  rw [smul_eq_mul,←Real.rpow_mul hx'.le,
    show (2:ℝ)*((p+1)/2-1) = p-1 by ring,
    Real.rpow_sub hx' p 1,Real.rpow_two,Real.rpow_one]
  norm_num
  field_simp

lemma gaussian_integrable {p : ℝ} (hp : -1 < p) :
    Integrable (fun z : ℝ => |z|^p) gaussian := by
  by_contra h
  have he := gaussian_moment hp
  rw [integral_undef h] at he
  have hg := Real.Gamma_pos_of_pos (by linarith : 0 < (p+1)/2)
  exact (show 0 < (√Real.pi)⁻¹ * Real.Gamma ((p+1)/2) by positivity).ne he

lemma gaussian_second : (∫ z : ℝ, z^2 ∂gaussian) = 1/2 := by
  have h := gaussian_moment (by norm_num : (-1:ℝ) < 2)
  simp only [Real.rpow_two,sq_abs,show ((2:ℝ)+1)/2 = 1/2+1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1/2:ℝ) ≠ 0),Real.Gamma_one_half_eq] at h
  rw [h]
  field_simp

lemma gaussian_cosine (t : ℝ) :
    (∫ z, Real.cos (z*t) ∂gaussian) = Real.exp (-(t^2)/4) := by
  rw [integral_cos_eq_re_charFun,gaussian,charFun_gaussianReal]
  have he : (t:ℂ)*(↑(0:ℝ))*Complex.I - ↑(↑(1/2:ℝ≥0):ℝ) * (t:ℂ)^2 / 2 =
      ((-(t^2)/4:ℝ):ℂ) := by push_cast; ring
  rw [he,←Complex.ofReal_exp,Complex.ofReal_re]

lemma gaussian_kernel {v : ℝ} (hv : 0 ≤ v) (y : ℝ) :
    (∫ z, kernT (2*√v*z) y ∂gaussian) =
      if y = 0 then 2*v else 2*(1-Real.exp (-(y^2*v)))/y^2 := by
  by_cases hy : y = 0
  · simp only [hy,kernT,↓reduceIte,mul_pow,Real.sq_sqrt hv]
    rw [integral_const_mul,gaussian_second]
    ring
  have he (z : ℝ) : y*(2*√v*z) = z*(2*√v*y) := by ring
  simp only [kernT,ite_eq_right hy,he]
  rw [integral_div,integral_const_mul,integral_sub (integrable_const _) (integrable_cos _),
    integral_const,probReal_univ,one_smul,gaussian_cosine,mul_pow,mul_pow,Real.sq_sqrt hv]
  ring_nf

end Kpz.Profile.Optical
