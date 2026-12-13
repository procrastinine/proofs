module

public import Squeezing.ExchangeStarRabi

@[expose] public section

/-!
# Differentiating the two-level propagator

The tangent to the unit axis (α, τ) is η times the perpendicular
axis. Separating this rotation from the derivatives of the scalar
phase and the oscillation angle simplifies the connection.
-/

noncomputable section
namespace Squeezing.ExchangeStar.Rabi
open Complex (I)
open scoped ComplexConjugate

def η (r z : ℝ) := 2*mix r*Ω / L r z^2
def angleSlope (r u z : ℝ) := u*(2*z-r*Ω) / L r z

theorem L_deriv {r : ℝ} (hr : |r| < 1) (z : ℝ) :
    HasDerivAt (L r) ((4*z-2*Ω*r)/L r z) z := by
  have ht := hasDerivAt_id' z
  have hp : Ω^2-4*Ω*r*z+4*z^2 ≠ 0 := by rw [← L_sq hr.le]; exact pow_ne_zero _ (L_pos hr z).ne'
  have hd := (((ht.const_mul (4*Ω*r)).const_sub (Ω^2)).add ((ht.pow 2).const_mul 4)).sqrt hp
  convert hd using 1
  · rfl
  norm_num [L]
  ring

theorem gap_deriv (r z : ℝ) : HasDerivAt (gap r) (-(2*r)) z := by
  simpa only [gap,mul_one] using! ((hasDerivAt_id' z).const_mul (2*r)).const_sub Ω

theorem α_deriv {r : ℝ} (hr : |r| < 1) (z : ℝ) :
    HasDerivAt (α r) (-τ r z*η r z) z := by
  have hp := L_pos hr z
  convert (gap_deriv r z).div (L_deriv hr z) hp.ne' using 1
  · rfl
  unfold τ η gap
  field_simp
  rw [mix_sq hr.le,L_sq hr.le]
  ring

theorem τ_deriv {r : ℝ} (hr : |r| < 1) (z : ℝ) :
    HasDerivAt (τ r) (α r z*η r z) z := by
  have hp := L_pos hr z
  have hd := ((hasDerivAt_id' z).const_mul 2).mul_const (mix r)
  convert hd.div (L_deriv hr z) hp.ne' using 1
  · rfl
  unfold α η gap
  field_simp
  rw [L_sq hr.le]
  ring

theorem phase_conj (r u z : ℝ) : conj (phase r u z) * phase r u z = 1 := by
  rw [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,phase,
    show -I*(u:ℂ)*(gap r z:ℂ)/2 = ((-(u*gap r z/2):ℝ):ℂ)*I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I,one_pow,Complex.ofReal_one]

theorem phase_deriv (r u z : ℝ) :
    HasDerivAt (phase r u) (phase r u z * (I*(u*r:ℝ))) z := by
  have hd := (((gap_deriv r z).ofReal_comp.const_mul (-I*(u:ℂ))).div_const 2).cexp
  convert hd using 1
  · rfl
  unfold phase
  push_cast
  ring

theorem angle_deriv {r : ℝ} (hr : |r| < 1) (u z : ℝ) :
    HasDerivAt (fun t => u*L r t/2) (angleSlope r u z) z := by
  convert ((L_deriv hr z).const_mul u).div_const 2 using 1
  unfold angleSlope
  ring

theorem X_deriv {r : ℝ} (hr : |r| < 1) (u z : ℝ) :
    HasDerivAt (X r u) (-Y r u z * angleSlope r u z) z :=
  (angle_deriv hr u z).cos

theorem Y_deriv {r : ℝ} (hr : |r| < 1) (u z : ℝ) :
    HasDerivAt (Y r u) (X r u z * angleSlope r u z) z :=
  (angle_deriv hr u z).sin

def tangent₀ (p a b x y t h : ℝ) : ℂ :=
  I*(p:ℂ)*((x:ℂ)+I*a*y) + ((-y*t:ℝ):ℂ) + I*((-b*h*y+a*x*t:ℝ):ℂ)

def tangent₁ (p a b x y t h : ℝ) : ℂ :=
  I*(p:ℂ)*(-I*b*y) - I*((a*h*y+b*x*t:ℝ):ℂ)

theorem derivative₀ {r : ℝ} (hr : |r| < 1) (u z : ℝ) :
    HasDerivAt (fun v => U r u v 0 0) (phase r u z *
      tangent₀ (u*r) (α r z) (τ r z) (X r u z) (Y r u z) (angleSlope r u z) (η r z)) z := by
  have h := (phase_deriv r u z).mul ((X_deriv hr u z).ofReal_comp.add
    (((α_deriv hr z).ofReal_comp.const_mul I).mul (Y_deriv hr u z).ofReal_comp))
  simp_rw [closed hr]
  convert h using 1
  · rfl
  simp only [Pi.add_apply,Pi.mul_apply]
  unfold tangent₀
  push_cast
  ring

theorem derivative₁ {r : ℝ} (hr : |r| < 1) (u z : ℝ) :
    HasDerivAt (fun v => U r u v 1 0) (phase r u z *
      tangent₁ (u*r) (α r z) (τ r z) (X r u z) (Y r u z) (angleSlope r u z) (η r z)) z := by
  have h := (phase_deriv r u z).mul
    (((τ_deriv hr z).ofReal_comp.const_mul (-I)).mul (Y_deriv hr u z).ofReal_comp)
  simp_rw [closed hr]
  convert h using 1
  · rfl
  simp only [Pi.mul_apply]
  unfold tangent₁
  push_cast
  ring

end Squeezing.ExchangeStar.Rabi
