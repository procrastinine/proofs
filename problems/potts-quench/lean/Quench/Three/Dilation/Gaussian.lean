module

public import Quench.Three.Dilation.Shift
public import Quench.Response.Integral
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian convolution in the logarithm of circumference
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic.Dilation

open scoped Real


open MeasureTheory Real

def weight (t : ℝ) := exp (-(3/4)*t) + exp (9/10*t)

def RealGrowth (g : ℝ → ℂ) : Prop :=
  Continuous g ∧ ∃ C : ℝ, 0 < C ∧ ∀ t, ‖g t‖ ≤ C * weight t

def gaussian (n : ℕ) (z : ℂ) :=
  ((n:ℂ)+1)/↑(√π) * Complex.exp (-(((n:ℂ)+1)*z)^2)

def smooth (n : ℕ) (g : ℝ → ℂ) (z : ℂ) :=
  ∫ t : ℝ, g t * gaussian n (z-t)

variable {g f : ℝ → ℂ} {C r t d : ℝ}

theorem weight_pos (t : ℝ) : 0 < weight t := by unfold weight; positivity

theorem weight_le (t r : ℝ) : weight t ≤ weight r * exp |t-r| := by
  rw [weight,weight,add_mul,← exp_add,← exp_add]
  apply add_le_add <;> rw [exp_le_exp] <;> linarith [le_abs_self (t-r), neg_le_abs (t-r)]

theorem weight_abs (t : ℝ) : weight t ≤ 2 * exp |t| := by
  simpa [weight,one_add_one_eq_two] using weight_le t 0

theorem gaussian_norm (n : ℕ) (z : ℂ) :
    ‖gaussian n z‖ = ((n:ℝ)+1)/√π * exp (((n+1:ℝ)*z.im)^2 - ((n+1:ℝ)*z.re)^2) := by
  rw [gaussian,norm_mul,norm_div,Complex.norm_exp,
    show (n:ℂ)+1 = (((n:ℝ)+1:ℝ):ℂ) by push_cast; rfl,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  simp only [pow_two,Complex.neg_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero,neg_sub]

theorem gaussian_real (n : ℕ) (t : ℝ) :
    gaussian n t = ↑(((n:ℝ)+1)/√π * exp (-(((n:ℝ)+1)*t)^2)) := by
  unfold gaussian
  push_cast
  rfl

theorem RealGrowth.smooth_add (_ : RealGrowth g) (a : ℝ) (n : ℕ) (z : ℂ) :
    smooth n (fun t => g (t+a)) z = smooth n g (z+a) := by
  unfold smooth
  rw [← integral_add_right_eq_self (fun t : ℝ => g t * gaussian n (z+a-t)) a]
  simp only [Complex.ofReal_add,add_sub_add_right_eq_sub]

theorem smooth_const_mul (n : ℕ) (c : ℂ) (g : ℝ → ℂ) (z : ℂ) :
    smooth n (fun t => c * g t) z = c * smooth n g z := by
  simp only [smooth,mul_assoc,integral_const_mul]


theorem damping (t a : ℝ) (ha : 1 ≤ a) :
    |t| - (a*t)^2 ≤ 1 - t^2/2 := by
  have h : t^2 ≤ (a*t)^2 := by
    rw [mul_pow]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ ha)
  nlinarith [sq_nonneg (|t|-1),sq_abs t]

theorem weighted_bound (n : ℕ) (t : ℝ) (z : ℂ) :
    weight t * ‖gaussian n (z-t)‖ ≤
      weight z.re * (((n:ℝ)+1)/√π * exp (((n+1:ℝ)*z.im)^2+1)) *
        exp (-(1/2:ℝ)*(t-z.re)^2) := by
  refine (mul_le_mul_of_nonneg_right (weight_le t z.re) (norm_nonneg _)).trans ?_
  rw [gaussian_norm,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,
    mul_assoc,mul_assoc,mul_assoc,mul_left_comm (exp _),← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (weight_pos _).le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  linarith only [damping (t-z.re) (n+1) (by simp)]

theorem weight_integrable (n : ℕ) (z : ℂ) :
    Integrable (fun t : ℝ => weight t * ‖gaussian n (z-t)‖) := by
  have h : Integrable (fun t => exp (-(1/2:ℝ)*(t-z.re)^2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : 0 < (1/2:ℝ))).comp_sub_right _
  refine (h.const_mul (weight z.re * (((n:ℝ)+1)/√π * exp (((n+1:ℝ)*z.im)^2+1)))).mono'
    (by unfold weight gaussian; fun_prop) ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (mul_nonneg (weight_pos _).le (norm_nonneg _))]
  exact weighted_bound n t z

theorem RealGrowth.smooth_integrable (hg : RealGrowth g) (n : ℕ) (z : ℂ) :
    Integrable (fun t : ℝ => g t * gaussian n (z-t)) := by
  obtain ⟨hc,C,_,h⟩ := hg
  refine ((weight_integrable n z).const_mul C).mono' (by unfold gaussian; fun_prop) ?_
  filter_upwards with t
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h t) (norm_nonneg _)

theorem smooth_sum {ι : Type*} (n : ℕ) (s : Finset ι) (g : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, RealGrowth (g i)) (z : ℂ) :
    smooth n (fun t => ∑ i ∈ s, g i t) z = ∑ i ∈ s, smooth n (g i) z := by
  simp only [smooth,Finset.sum_mul]
  exact integral_finsetSum _ fun i hi => (h i hi).smooth_integrable n z
end Quench.Potts.Three.Magnetic.Dilation
end
