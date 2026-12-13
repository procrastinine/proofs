module

public import Quench.Three.Fusion.Angles
public import Quench.Three.Fusion.Turn

/-!
# Three-state scalar normalizations

The factor in the first fusion equation is a triple-angle tangent. In
the second one the overall scale is the squared double-angle cosine.
Both follow from angle addition without a choice of complex root.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

variable {t : ℂ}

theorem param_c (h : t.im ≠ 0) : param t * c t = D₃ * Complex.sin (θ t) := by
  rw [param, Complex.tan_eq_sin_div_cos, mul_assoc, ← c, div_mul_cancel₀ _ (c_ne h)]

theorem param_c_sq (h : t.im ≠ 0) :
    (param t)^2 * (c t)^2 = 3 * Complex.sin (θ t)^2 := by
  rw [← mul_pow, param_c h, mul_pow, D₃_sq]

theorem circle (t : ℂ) : Complex.sin (θ t)^2 + c t ^2 = 1 :=
  Complex.sin_sq_add_cos_sq _

theorem sin_triple (h : t.im ≠ 0) :
    Complex.sin (3 * θ t) =
      Complex.sin (θ t) * c t ^2 * ((3+param t)*(3-param t))/3 := by
  rw [Complex.sin_three_mul]
  linear_combination -3 * Complex.sin (θ t) * circle t +
    (Complex.sin (θ t) / 3) * param_c_sq h

theorem cos_triple (h : t.im ≠ 0) :
    Complex.cos (3 * θ t) = c t ^3 * ((1+param t)*(1-param t)) := by
  rw [Complex.cos_three_mul]
  change 4*c t ^3 - 3*c t = _
  linear_combination 3 * c t * circle t + c t * param_c_sq h

theorem tangentSq_param (h : t.im ≠ 0) :
    tangentSq (param t) = Complex.tan (Real.pi * t/2)^2 := by
  have he : (Real.pi : ℂ) * t / 2 = 3 * θ t := by
    simp only [θ, ell, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  rw [he, Complex.tan_eq_sin_div_cos, sin_triple h, cos_triple h, tangentSq]
  field_simp [c_ne h, param_p1 h, param_m1 h]
  linear_combination 9 * ((3+param t)*(3-param t))^2 * param_c_sq h

/-- The denominator before raising to the number of bonds. -/
def normW (t : ℂ) := 2 * Complex.cos (Real.pi * t/3)

theorem normW_param (h : t.im ≠ 0) :
    normW (t+1/2) = c t ^2 * ((3+param t)*(1-param t)) / D₃ := by
  have he : (Real.pi : ℂ) * (t+1/2) / 3 = 2 * θ t + (ell : ℂ) := by
    simp only [θ, ell, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  rw [normW, he, Complex.cos_add, cos_atom, sin_atom, Complex.sin_two_mul,
    Complex.cos_two_mul']
  change 2 * ((c t ^ 2 - Complex.sin (θ t) ^ 2) * (D₃/2) -
    2 * Complex.sin (θ t) * c t * (1 / 2)) = _
  apply (eq_div_iff D₃_ne).mpr
  linear_combination (c t ^ 2 - Complex.sin (θ t)^2) * D₃_sq +
    param_c_sq h + 2 * c t * param_c h

theorem normW_ne (h : t.im ≠ 0) : normW t ≠ 0 := by
  have h' : (t-1/2).im ≠ 0 := by simpa using h
  have he := normW_param h'
  rw [sub_add_cancel] at he
  rw [he]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (c_ne h'))
      (mul_ne_zero (param_p3 h') (param_m1 h'))) D₃_ne

theorem factor_param (h : t.im ≠ 0) :
    factor (param t) = (d (1+t) * d (-(t+3)) / normW (t+1/2))^2 := by
  rw [factor, denom, d_one_add h, d_neg, d_three, normW_param h]
  field_simp [c_ne h, param_p3 h, param_m1 h, D₃_ne]
  rw [D₃_sq]
  ring

end Quench.Potts.Three.Spectral
end
