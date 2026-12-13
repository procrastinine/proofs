module

public import Quench.Bethe.Logistic

/-!
# The critical rapidity density is its own Fourier transform
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe

open MeasureTheory Set Real
open scoped ComplexConjugate


private def argument (t : ℝ) : ℂ := (1:ℂ)/2 + ↑t * Complex.I

private theorem half_beta (t : ℝ) :
    Complex.betaIntegral (argument t) (1-argument t) =
    (↑(2*π:ℝ):ℂ) * (density t : ℂ) := by
  have hre : (argument t).re = 1/2 := by norm_num [argument]
  have hi : (π:ℂ) * argument t = (↑(π*t) : ℂ) * Complex.I + π/2 := by
    unfold argument
    push_cast
    ring
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by rw [hre];norm_num)
    (by rw [Complex.sub_re,hre];norm_num),Complex.Gamma_mul_Gamma_one_sub,
    show argument t + (1-argument t) = 1 by ring,Complex.Gamma_one,div_one,hi,Complex.sin_add_pi_div_two,Complex.cos_mul_I,
    ← Complex.ofReal_cosh, density]
  push_cast
  ring

private theorem density_logistic (x : ℝ) :
    (1-sigmoid (2*π*x)) * exp (π*x) = density x := by
  rw [← sigmoid_neg,sigmoid_def,neg_neg,density,cosh_eq,
    show 2*π*x = π*x + π*x by ring,exp_add,exp_neg]
  have h := exp_pos (π*x)
  field_simp
  ring

theorem density_fourier (t : ℝ) :
    (∫ x : ℝ, (density x:ℂ) * Complex.exp (↑(2*π*x*t)*Complex.I)) = (density t:ℂ) := by
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (show (2:ℝ)*π ≠ 0 by positivity))
  rw [← half_beta,sigmoid_beta]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have h : ↑(2*π*x) * argument t = (↑(π*x):ℂ)+↑(2*π*x*t)*Complex.I := by
    unfold argument
    push_cast
    ring
  rw [h,Complex.exp_add,← Complex.ofReal_exp,← mul_assoc,
    ← Complex.ofReal_mul,density_logistic]

end Quench.Bethe
end
