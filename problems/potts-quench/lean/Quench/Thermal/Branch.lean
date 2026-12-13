module

public import Quench.Thermal.Rigidity

/-!
# The branch of the inverse cylinder kernel in the right half-plane

Removing one exponential from the denominator leaves a product of
two factors of positive real part. This product avoids the negative
real axis, so one principal power suffices throughout the half-plane.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex Metric
open scoped Real

namespace Quench.Thermal

def denominator (θ : ℝ) (z : ℂ) := 2 * (cosh z - cos θ)

def reduced (θ : ℝ) (z : ℂ) := exp (-z) * denominator θ z

def inverseBranch (x θ : ℝ) (z : ℂ) := exp (x*z) * reduced θ z ^ (x:ℂ)

variable {x r θ : ℝ} {z c : ℂ}

theorem denominator_real (θ r : ℝ) :
    denominator θ r = ↑(2*(Real.cosh r - Real.cos θ)) := by
  simp only [denominator,ofReal_mul,ofReal_ofNat,ofReal_sub,ofReal_cosh,ofReal_cos]

theorem denominator_even (θ : ℝ) (z : ℂ) : denominator θ (-z) = denominator θ z := by
  simp [denominator]

theorem denominator_shift (θ : ℝ) (z : ℂ) :
    denominator θ (translate π z) = -denominator (θ+π) z := by
  rw [denominator,denominator,translate,cosh_add_pi_mul_I,ofReal_add,cos_add_pi]
  ring

theorem denominator_period (θ : ℝ) (z : ℂ) :
    denominator θ (translate (2*π) z) = denominator θ z := by
  rw [two_mul,← translate_add,denominator_shift,denominator_shift,neg_neg]
  simp only [denominator,ofReal_add,cos_add_pi,neg_neg]

theorem denominator_zero (hc : c.re = 0) (hi : |c.im| = θ) : denominator θ c = 0 := by
  have he : c = (c.im:ℂ)*I := by simpa [hc] using (re_add_im c).symm
  rw [denominator]
  rw [he,cosh_mul_I,← hi,← ofReal_cos,← ofReal_cos,Real.cos_abs,sub_self,mul_zero]

theorem denominator_lipschitz (hc : c.re = 0) (hi : |c.im| = θ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ w in 𝓝 c, ‖denominator θ w‖ ≤ A * dist w c := by
  have hd : DifferentiableAt ℂ (denominator θ) c := by unfold denominator;fun_prop
  obtain ⟨A,hA,he⟩ := hd.isBigO_sub.exists_pos
  refine ⟨A,hA,?_⟩
  filter_upwards [he.bound] with w hw
  simpa only [denominator_zero hc hi,sub_zero,dist_eq_norm] using hw

theorem reduced_product (θ : ℝ) (z : ℂ) :
    reduced θ z = (1-exp (-z+θ*I)) * (1-exp (-z + -(↑θ:ℂ)*I)) := by
  rw [reduced,denominator,mul_sub,two_cosh,two_cos,Complex.exp_add,Complex.exp_add,
    neg_mul,Complex.exp_neg,Complex.exp_neg]
  have hz := Complex.exp_ne_zero z
  have ht := Complex.exp_ne_zero ((θ:ℂ)*I)
  field_simp
  ring

theorem slit_product {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) : a*b ∈ slitPlane := by
  rw [mem_slitPlane_iff,mul_re,mul_im]
  by_cases h : a.re*b.im + a.im*b.re = 0
  · left
    apply pos_of_mul_pos_right _ ha.le
    have he : a.re * (a.re*b.re - a.im*b.im) =
        a.re^2*b.re + a.im^2*b.re := by
      linear_combination -a.im * h
    rw [he]
    positivity
  · exact Or.inr h

theorem reduced_slit (θ : ℝ) (hz : 0 < z.re) : reduced θ z ∈ slitPlane := by
  have h (t : ℝ) : 0 < (1-exp (-z+t*I)).re := by
    rw [sub_re,one_re]
    refine sub_pos.mpr ((re_le_norm _).trans_lt ?_)
    rw [norm_exp,Real.exp_lt_one_iff]
    simpa using hz
  rw [reduced_product,← ofReal_neg]
  exact slit_product (h θ) (h (-θ))

theorem reduced_norm (θ : ℝ) (hz : 0 ≤ z.re) : ‖reduced θ z‖ ≤ 4 := by
  have h (t : ℝ) : ‖1-exp (-z+t*I)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,norm_exp]
    have ht : Real.exp (-z + t*I).re ≤ 1 := Real.exp_le_one_iff.mpr (by simpa using hz)
    linarith
  rw [reduced_product,← ofReal_neg,norm_mul,show (4:ℝ) = 2*2 by norm_num]
  exact mul_le_mul (h θ) (h (-θ)) (norm_nonneg _) zero_le_two

theorem inverseBranch_analytic (x θ : ℝ) (hz : 0 < z.re) :
    AnalyticAt ℂ (inverseBranch x θ) z := by
  have hd : DifferentiableOn ℂ (inverseBranch x θ) {w | 0 < w.re} := by
    intro w hw
    have hf : DifferentiableAt ℂ (reduced θ) w := by unfold reduced denominator;fun_prop
    exact ((show DifferentiableAt ℂ (fun z => exp (x*z)) w by fun_prop).mul
      (hf.cpow_const (c := (x:ℂ)) (reduced_slit θ hw))).differentiableWithinAt
  exact hd.analyticAt ((continuous_re.tendsto z).eventually (lt_mem_nhds hz))

theorem inverseBranch_norm (x θ : ℝ) (z : ℂ) :
    ‖inverseBranch x θ z‖ = ‖denominator θ z‖ ^ x := by
  rw [inverseBranch,norm_mul,norm_exp,norm_cpow_real,reduced,norm_mul,norm_exp,
    Real.mul_rpow (Real.exp_pos _).le (norm_nonneg _),← Real.exp_mul,← mul_assoc,
    ← Real.exp_add,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,neg_re,
    show x*z.re + -z.re*x = 0 by ring,Real.exp_zero,one_mul]

theorem inverseBranch_real (x θ : ℝ) (hr : 0 < r) :
    inverseBranch x θ r = ↑((2*(Real.cosh r-Real.cos θ))^x) := by
  have hp := cylinder_gap hr θ
  rw [inverseBranch,reduced,denominator_real,← ofReal_neg,← ofReal_exp,← ofReal_mul,← ofReal_exp,
    ← ofReal_mul,← ofReal_cpow (mul_pos (Real.exp_pos _) hp).le,← ofReal_mul,
    Real.mul_rpow (Real.exp_pos _).le hp.le,← Real.exp_mul,← mul_assoc,← Real.exp_add,
    show x*r + -r*x = 0 by ring,Real.exp_zero,one_mul]

theorem inverseBranch_shift (x θ : ℝ) (z : ℂ) :
    inverseBranch x θ (translate π z) = exp (x*(π*I)) * inverseBranch x (θ+π) z := by
  have he : reduced θ (translate π z) = reduced (θ+π) z := by
    rw [reduced,reduced,denominator_shift,translate,show -(z + ↑π*I) = -z - ↑π*I by ring,
      exp_sub_pi_mul_I,neg_mul_neg]
  rw [inverseBranch,inverseBranch,he,translate,mul_add,Complex.exp_add]
  ring

end Quench.Thermal
end
