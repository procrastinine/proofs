module

public import Squeezing.SpectrumSumRule

@[expose] public section

/-!
# Two static commutators control thermal speed
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

open ChainOperators GuardHilbert Conjecture HybridGibbs
open scoped InnerProductSpace
variable {N : ℕ} {r ε β : ℝ}

namespace Magnet

variable (m : Magnet N)

private theorem positive_gap {p q x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x) (hq : 0 ≤ q)
    (h : p = q * Real.exp (β*x)) :
    (p+q)*x^2 ≤ (1+2/β)*((p-q)*x)+(p-q)*x*x^2 := by
  have hk : q*(β*x) ≤ p-q := by
    rw [h]
    linear_combination q * Real.add_one_le_exp (β*x)
  have hh : 0 ≤ p-q := le_trans (by positivity) hk
  have ht : 2*q*x^2 ≤ 2/β*((p-q)*x) := by
    field_simp
    linear_combination x * hk
  have ht' : 0 ≤ 1+x^2-x := by nlinarith [sq_nonneg (x-1/2)]
  linear_combination ht + ((p-q)*x) * ht'

theorem gap_rule {p q x : ℝ} (hβ : 0 < β) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : p = q * Real.exp (β*x)) :
    (p+q)*x^2 ≤ (1+2/β)*((p-q)*x)+(p-q)*x*x^2 := by
  rcases le_total 0 x with hx|hx
  · exact positive_gap hβ hx hq h
  have hr : q = p * Real.exp (β*(-x)) := by
    rw [h,mul_assoc,←Real.exp_add,mul_neg,add_neg_cancel,Real.exp_zero,mul_one]
  linear_combination positive_gap hβ (neg_nonneg.mpr hx) hp hr

namespace Frame

variable {m} (b : m.Frame)

theorem ratio (β : ℝ) (i j : b.ι) :
    b.prob β i = b.prob β j * Real.exp (β*(b.E j-b.E i)) := by
  rw [prob,prob,div_mul_eq_mul_div,←Real.exp_add]
  congr 2
  ring

include b in
theorem moment_bound (hβ : 0 < β) :
    m.gapMoment β ≤ (1+2/β)*gibbs m.H (m.curvature m.A) β + gibbs m.H (m.curvature m.D) β := by
  rw [gapMoment,b.symmetrized,b.sum_rule,b.sum_rule,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [b.velocity,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have ht := gap_rule hβ (b.prob_pos β i).le (b.prob_pos β j).le (b.ratio β i j)
  linear_combination ‖b.entry m.A i j‖^2 * ht

end Frame

/-- The first and third energy sum rules give a bound on the second moment.
The right side is independent of eigenvectors and thermal averages. -/
theorem speed (hβ : 0 < β) :
    m.gapMoment β ≤ (1+2/β)*‖m.curvature m.A‖ + ‖m.curvature m.D‖ :=
  (m.frame.moment_bound hβ).trans (add_le_add
    (mul_le_mul_of_nonneg_left (m.frame.upper _ β) (by positivity)) (m.frame.upper _ β))

end Magnet

end Squeezing.RotationSpectrum
