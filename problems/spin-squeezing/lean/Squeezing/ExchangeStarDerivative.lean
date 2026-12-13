module

public import Squeezing.ExchangeStarCoefficients
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Differentiation in the squared offset

Factoring out the odd prefactor z leaves a smooth function of h = z²
on the nonnegative axis. Its first three derivatives are elementary
because the perturbed frequency stays above Ω.
-/

noncomputable section
namespace Squeezing.ExchangeStar
namespace Radial

def radius (h : ℝ) := Real.sqrt (Ω^2+4*h)

def F₀ (u l : ℝ) := 2*Ω*(u/l^2 - Real.sin (u*l)/l^3)
def F₁ (u l : ℝ) :=
  2*Ω*(-4*u/l^4 - 2*u*Real.cos (u*l)/l^4 + 6*Real.sin (u*l)/l^5)
def F₂ (u l : ℝ) :=
  2*Ω*(32*u/l^6 + 28*u*Real.cos (u*l)/l^6 + 4*u^2*Real.sin (u*l)/l^5 -
    60*Real.sin (u*l)/l^7)
def F₃ (u l : ℝ) :=
  2*Ω*(-384*u/l^8 - 456*u*Real.cos (u*l)/l^8 - 96*u^2*Real.sin (u*l)/l^7 +
    8*u^3*Real.cos (u*l)/l^6 + 840*Real.sin (u*l)/l^9)

theorem radius_zero : radius 0 = Ω := by simp [radius,Real.sqrt_sq omega_pos.le]

theorem radius_ge {h : ℝ} (hh : 0 ≤ h) : Ω ≤ radius h := by
  conv_lhs => rw [← Real.sqrt_sq omega_pos.le]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

theorem radius_deriv_of_pos {h : ℝ} (hp : 0 < Ω^2+4*h) : HasDerivAt radius (2/radius h) h := by
  have hl := (((hasDerivAt_id' h).const_mul 4).const_add (Ω^2)).sqrt hp.ne'
  convert hl using 1
  · rfl
  unfold radius
  ring

theorem radius_deriv {h : ℝ} (hh : 0 ≤ h) : HasDerivAt radius (2/radius h) h := by
  have := omega_pos
  exact radius_deriv_of_pos (by positivity)

theorem deriv₀_of_pos (u : ℝ) {h : ℝ} (hh : 0 < Ω^2+4*h) :
    HasDerivAt (fun x => F₀ u (radius x)) (F₁ u (radius h)) h := by
  have hl := radius_deriv_of_pos hh
  have hp : radius h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  have ht := ((hasDerivAt_const h u).div (hl.pow 2) (pow_ne_zero _ hp)).sub
    ((hl.const_mul u).sin.div (hl.pow 3) (pow_ne_zero _ hp))
  convert ht.const_mul (2*Ω) using 1
  · rfl
  norm_num [F₁,omega_pos.ne']
  field_simp
  ring

theorem deriv₁_of_pos (u : ℝ) {h : ℝ} (hh : 0 < Ω^2+4*h) :
    HasDerivAt (fun x => F₁ u (radius x)) (F₂ u (radius h)) h := by
  have hl := radius_deriv_of_pos hh
  have hp : radius h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  have hu := hl.const_mul u
  have ht := (((hasDerivAt_const h (-4*u)).div (hl.pow 4) (pow_ne_zero _ hp)).sub
    ((hu.cos.const_mul (2*u)).div (hl.pow 4) (pow_ne_zero _ hp))).add
    ((hu.sin.const_mul 6).div (hl.pow 5) (pow_ne_zero _ hp))
  convert ht.const_mul (2*Ω) using 1
  · rfl
  norm_num [F₂,omega_pos.ne']
  field_simp
  ring

theorem deriv₀ (u : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    HasDerivAt (fun x => F₀ u (radius x)) (F₁ u (radius h)) h := by
  have := omega_pos
  exact deriv₀_of_pos u (by positivity)

theorem deriv₁ (u : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    HasDerivAt (fun x => F₁ u (radius x)) (F₂ u (radius h)) h := by
  have := omega_pos
  exact deriv₁_of_pos u (by positivity)

theorem deriv₂ (u : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    HasDerivAt (fun x => F₂ u (radius x)) (F₃ u (radius h)) h := by
  have hl := radius_deriv hh
  have hp := (omega_pos.trans_le (radius_ge hh)).ne'
  have hu := hl.const_mul u
  have ht := ((((hasDerivAt_const h (32*u)).div (hl.pow 6) (pow_ne_zero _ hp)).add
    ((hu.cos.const_mul (28*u)).div (hl.pow 6) (pow_ne_zero _ hp))).add
    ((hu.sin.const_mul (4*u^2)).div (hl.pow 5) (pow_ne_zero _ hp))).sub
    ((hu.sin.const_mul 60).div (hl.pow 7) (pow_ne_zero _ hp))
  convert ht.const_mul (2*Ω) using 1
  · rfl
  norm_num [F₃,omega_pos.ne']
  field_simp
  ring

theorem at_zero₀ (u : ℝ) : F₀ u (radius 0) = B₁ u := by
  have := omega_pos
  rw [F₀,radius_zero,B₁,mul_comm u Ω]
  field_simp

theorem at_zero₁ (u : ℝ) : F₁ u (radius 0) = B₃ u := by
  have := omega_pos
  rw [F₁,radius_zero,B₃,mul_comm u Ω]
  field_simp

theorem at_zero₂ (u : ℝ) : F₂ u (radius 0)/2 = B₅ u := by
  have := omega_pos
  rw [F₂,radius_zero,B₅,mul_comm u Ω]
  field_simp

theorem factored (u z : ℝ) : A u z = z * F₀ u (radius (z^2)) := by
  have ho := omega_pos
  have hp := frequency_pos z
  have hs : frequency z^2 = Ω^2 + 4*z^2 := by
    exact Real.sq_sqrt (by positivity)
  rw [A,F₀,show radius (z^2) = frequency z from rfl,← hs]
  field_simp

end Radial
end Squeezing.ExchangeStar
