module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# The linear noise coefficient for a flat frequency density

A nonnegative Laplace integral turns the half-line integral of
$(1-\cos x)/x^2$ into the integral of $1/(1+v^2)$. Integrability of
the two-variable kernel follows by taking the integral in the
oscillatory coordinate first.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency

open Filter MeasureTheory Set
open scoped Topology

def kernel (x : ℝ) := Real.sinc (x/2)^2/2

def laplace (v x : ℝ) := v * (Real.exp (-v*x) * (1-Real.cos x))

theorem kernel_eq {x : ℝ} (hx : x ≠ 0) : kernel x = (1-Real.cos x)/x^2 := by
  rw [kernel,Real.sinc_of_ne_zero (div_ne_zero hx (by norm_num))]
  conv_rhs => lhs; rhs; rw [show x = 2*(x/2) by ring,Real.cos_two_mul',Real.cos_sq']
  field_simp
  ring

theorem kernel_zero : kernel 0 = 1/2 := by simp [kernel]

theorem kernel_nonneg (x : ℝ) : 0 ≤ kernel x := by unfold kernel; positivity

theorem kernel_continuous : Continuous kernel :=
  ((Real.continuous_sinc.comp (continuous_id'.div_const 2)).pow 2).div_const 2

theorem kernel_le (x : ℝ) : kernel x ≤ 1/2 := by
  rw [kernel]
  have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (x/2)) 2
  rw [sq_abs,one_pow] at h
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem kernel_tail {x : ℝ} (hx : 0 < x) : kernel x ≤ 2/x^2 := by
  rw [kernel_eq hx.ne']
  exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos x]) (sq_nonneg _)

theorem laplace_nonneg {v : ℝ} (hv : 0 < v) (x : ℝ) : 0 ≤ laplace v x :=
  mul_nonneg hv.le (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.cos_le_one _)))

theorem complex_real (v x : ℝ) :
    (Complex.exp ((-(v:ℂ) + Complex.I)*x)).re = Real.exp (-v*x)*Real.cos x := by
  simp [Complex.exp_re]

theorem damped_cos {v : ℝ} (hv : 0 < v) :
    IntegrableOn (fun x => Real.exp (-v*x)*Real.cos x) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), Real.exp (-v*x)*Real.cos x) = v/(1+v^2) := by
  have h : (-(v:ℂ) + Complex.I).re < 0 := by simpa using hv
  have hi := integrableOn_exp_mul_complex_Ioi h 0
  constructor
  · simp_rw [←complex_real v]
    exact hi.re
  simp_rw [←complex_real v]
  change (∫ x : ℝ in Ioi 0,
    RCLike.re (Complex.exp ((-(v:ℂ) + Complex.I)*x))) = _
  rw [integral_re hi,integral_exp_mul_complex_Ioi h]
  change (-Complex.exp ((-(v:ℂ) + Complex.I) * ((0:ℝ):ℂ)) / (-(v:ℂ) + Complex.I)).re = _
  simp [Complex.div_re,Complex.normSq_apply]
  ring

theorem laplace_x {v : ℝ} (hv : 0 < v) :
    IntegrableOn (laplace v) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), laplace v x) = (1+v^2)⁻¹ := by
  have hi := integrableOn_exp_mul_Ioi (neg_neg_of_pos hv) 0
  obtain ⟨hc,he⟩ := damped_cos hv
  have hl : laplace v = fun x => v*(Real.exp (-v*x)-Real.exp (-v*x)*Real.cos x) := by
    funext x
    rw [laplace,mul_sub (Real.exp _),mul_one]
  rw [hl]
  refine ⟨(hi.sub hc).const_mul v,?_⟩
  rw [integral_const_mul,integral_sub hi hc,integral_exp_mul_Ioi (neg_neg_of_pos hv),he,
    mul_zero,Real.exp_zero]
  field_simp
  ring

theorem laplace_v {x : ℝ} (hx : 0 < x) :
    (∫ v in Ioi (0:ℝ), laplace v x) = kernel x := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ)<2) hx
  have hg : Real.Gamma (2:ℝ) = 1 := by simp
  rw [hg,mul_one,Real.rpow_two] at h
  simp only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one] at h
  have he (v : ℝ) : laplace v x = v*Real.exp (-(x*v))*(1-Real.cos x) := by
    rw [laplace,neg_mul,mul_comm v x,mul_assoc]
  simp_rw [he]
  rw [integral_mul_const,h,kernel_eq hx.ne']
  ring

theorem laplace_integrable : Integrable (Function.uncurry laplace)
    ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hm : Continuous (Function.uncurry laplace) := by
    unfold Function.uncurry laplace
    fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact (laplace_x hv).1
  apply (integrable_inv_one_add_sq.integrableOn (s:=Ioi 0)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  change _ = ∫ x in Ioi (0:ℝ), ‖laplace v x‖
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (laplace_nonneg hv _)]
  exact (laplace_x hv).2.symm

theorem kernel_integral : (∫ x : ℝ in Ioi 0, kernel x) = Real.pi/2 := by
  calc
    _ = ∫ x : ℝ in Ioi 0, ∫ v : ℝ in Ioi 0, laplace v x :=
      setIntegral_congr_fun measurableSet_Ioi fun _ hx => (laplace_v hx).symm
    _ = ∫ v : ℝ in Ioi 0, ∫ x : ℝ in Ioi 0, laplace v x :=
      (integral_integral_swap laplace_integrable).symm
    _ = ∫ v : ℝ in Ioi 0, (1+v^2)⁻¹ :=
      setIntegral_congr_fun measurableSet_Ioi fun _ hv => (laplace_x hv).2
    _ = _ := by rw [integral_Ioi_inv_one_add_sq,Real.arctan_zero,sub_zero]

end Squeezing.PairNoise.Frequency
