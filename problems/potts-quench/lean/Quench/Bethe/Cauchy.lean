module

public import Quench.Rapidities.Smoothing
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The Poisson kernel. Normalization and cosine integral
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe

open MeasureTheory Set Real
open scoped ComplexConjugate


variable {a : ℝ}

private theorem rational_form (ha : 0 < a) :
    rational a = fun x => (1/(π*a)) * (1+(a⁻¹*x)^2)⁻¹ := by
  ext x
  simp only [rational]
  field_simp

theorem rational_integrable (ha : 0 < a) : Integrable (rational a) := by
  rw [rational_form ha]
  exact (integrable_inv_one_add_mul_sq (inv_ne_zero ha.ne')).const_mul _

theorem rational_mass (ha : 0 < a) : (∫ x, rational a x) = 1 := by
  rw [rational_form ha,integral_const_mul,integral_univ_inv_one_add_mul_sq,
    abs_of_pos (inv_pos.mpr ha)]
  field_simp

theorem rational_even (a : ℝ) : Function.Even (rational a) := by
  intro x
  rw [rational,rational,neg_sq]

@[fun_prop] theorem rational_continuous (ha : 0 < a) : Continuous (rational a) := by
  unfold rational
  exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)

theorem rational_cos_integral (ha : 0 < a) (x : ℝ) :
    (∫ t : ℝ in Ioi 0, exp (-a*t) * cos (x*t)) = π * rational a x := by
  let b : ℂ := -↑a + ↑x * Complex.I
  have h : b.re < 0 := by simpa [b]
  have h1 : ∀ t : ℝ, exp (-a*t) * cos (x*t) = RCLike.re (Complex.exp (b*↑t)) := by
    intro t
    simp [Complex.exp_re,b]
  simp_rw [h1]
  rw [integral_re (integrableOn_exp_mul_complex_Ioi h 0),integral_exp_mul_complex_Ioi h]
  simp [Complex.div_re,Complex.normSq_apply,rational,b]
  field_simp

end Quench.Bethe
end
