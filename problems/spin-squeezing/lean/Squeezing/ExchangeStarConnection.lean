module

public import Squeezing.ExchangeStarRabiDerivative
public import Squeezing.ExchangeStarResponse

@[expose] public section

/-!
# Response and transition from the matrix exponential

For each charge ratio with |r| < 1 the connection has a purely
imaginary diagonal term and one transition term. Both can be written
in terms of smooth radial functions evaluated at the perturbed frequency.
-/

noncomputable section
namespace Squeezing.ExchangeStar.Rabi
open Complex (I)
open scoped ComplexConjugate
open Radial

/-- The components of the adjoint of U times the derivative of its initial column. -/
def connection (r u z : ℝ) (i : Fin 2) : ℂ :=
  ∑ j, conj (U r u z j i) * deriv (fun v => U r u v j 0) z

def G₀ (u l : ℝ) := Ω * (1-Real.cos (u*l)) / l^2

def response (r u z : ℝ) := (1-r^2)*z*F₀ u (L r z)

def transition (r u z : ℝ) : ℂ :=
  (mix r:ℂ) * ((G₀ u (L r z):ℂ) + I*((gap r z * F₀ u (L r z)/2-u:ℝ):ℂ))

private theorem inner₀ (p a b x y t h : ℝ) (hab : a^2+b^2=1) (hxy : x^2+y^2=1) :
    conj ((x:ℂ)+I*a*y) * tangent₀ p a b x y t h +
      conj (-I*b*y) * tangent₁ p a b x y t h =
        I*((p+a*t-b*h*x*y:ℝ):ℂ) := by
  apply Complex.ext <;> simp [tangent₀,tangent₁,Complex.mul_re,Complex.mul_im]
  · linear_combination x*y*t*hab
  · linear_combination p*y^2*hab + (p+a*t)*hxy

private theorem inner₁ (p a b x y t h : ℝ) (hab : a^2+b^2=1) (hxy : x^2+y^2=1) :
    conj (-I*b*y) * tangent₀ p a b x y t h +
      conj ((x:ℂ)-I*a*y) * tangent₁ p a b x y t h =
        ((h*y^2:ℝ):ℂ) - I*((b*t+a*h*x*y:ℝ):ℂ) := by
  apply Complex.ext <;> simp [tangent₀,tangent₁,Complex.mul_re,Complex.mul_im,pow_two]
  · linear_combination h*y^2*hab
  · linear_combination -b*t*hxy

private theorem remove_phase {r : ℝ} (hr : |r| < 1) (u z : ℝ) (i : Fin 2) :
    connection r u z i =
      conj (block r u z 0 i) * tangent₀ (u*r) (α r z) (τ r z) (X r u z) (Y r u z)
        (angleSlope r u z) (η r z) +
      conj (block r u z 1 i) * tangent₁ (u*r) (α r z) (τ r z) (X r u z) (Y r u z)
        (angleSlope r u z) (η r z) := by
  rw [connection,Fin.sum_univ_two,(derivative₀ hr u z).deriv,(derivative₁ hr u z).deriv,
    closed hr,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,map_mul,map_mul]
  have hs (a b : ℂ) : conj (phase r u z)*a*(phase r u z*b) = a*b := by
    rw [show conj (phase r u z)*a*(phase r u z*b) =
      conj (phase r u z)*phase r u z*(a*b) by ring,phase_conj,one_mul]
  rw [hs,hs]

theorem XY (r u z : ℝ) : X r u z*Y r u z = Real.sin (u*L r z)/2 := by
  have hs := Real.sin_two_mul (u*L r z/2)
  rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] at hs
  unfold X Y
  linarith

theorem YY (r u z : ℝ) : Y r u z^2 = (1-Real.cos (u*L r z))/2 := by
  have hs := Real.cos_two_mul' (u*L r z/2)
  rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] at hs
  unfold Y
  linarith [Real.cos_sq_add_sin_sq (u*L r z/2)]

theorem diagonal {r : ℝ} (hr : |r| < 1) (u z : ℝ) :
    connection r u z 0 = I*(response r u z:ℂ) := by
  rw [remove_phase hr]
  apply (inner₀ (u*r) _ _ (X r u z) (Y r u z) (angleSlope r u z) (η r z) (unit hr z)
    (Real.cos_sq_add_sin_sq _)).trans
  congr 2
  rw [mul_assoc _ (X r u z),XY]
  have hp := L_pos hr z
  unfold response F₀ α τ angleSlope η gap
  field_simp
  rw [mix_sq hr.le]
  linear_combination u*r*L r z*(L_sq hr.le z)

theorem off_diagonal {r : ℝ} (hr : |r| < 1) (u z : ℝ) :
    connection r u z 1 = transition r u z := by
  rw [remove_phase hr]
  apply (inner₁ (u*r) _ _ (X r u z) (Y r u z) (angleSlope r u z) (η r z) (unit hr z)
    (Real.cos_sq_add_sin_sq _)).trans
  rw [mul_assoc _ (X r u z),XY,YY]
  have hp := L_pos hr z
  unfold transition G₀ F₀ α τ angleSlope η gap
  apply Complex.ext <;> simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,mul_zero,zero_sub,add_zero,zero_add,sub_zero] <;> field_simp
  linear_combination u*mix r*L r z*(L_sq hr.le z)

theorem central (u z : ℝ) : connection 0 u z 0 = I*(A u z:ℂ) := by
  rw [diagonal (by norm_num : |(0:ℝ)| < 1),response,factored]
  simp [L,radius]

end Squeezing.ExchangeStar.Rabi
