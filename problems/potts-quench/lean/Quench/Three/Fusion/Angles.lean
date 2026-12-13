module

public import Quench.Potts.Analytic.StripSine
public import Quench.Three.Fusion.Weights

/-!
# The three-colour spectral parameter

The weight of the physical row has a rational expression in x = √3 tan(πt/6).
The formulas for each shifted argument hold away from the real axis, where
all denominators involved are nonzero.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Inversion

def ell : ℝ := Real.pi / 6
def D₃ : ℂ := (Real.sqrt 3 : ℝ)
def θ (t : ℂ) := (ell : ℂ)*t
def c (t : ℂ) := Complex.cos (θ t)
def d (t : ℂ) := 2 * Complex.sin (θ t)
def param (t : ℂ) := D₃ * Complex.tan (θ t)

theorem ell_pos : 0 < ell := by unfold ell; positivity

theorem D₃_sq : D₃^2 = 3 := by
  unfold D₃
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem D₃_ne : D₃ ≠ 0 := by simp [D₃]

theorem sin_atom : Complex.sin (ell : ℂ) = 1/2 := by
  rw [← Complex.ofReal_sin, ell, Real.sin_pi_div_six]
  norm_num

theorem cos_atom : Complex.cos (ell : ℂ) = D₃/2 := by
  rw [← Complex.ofReal_cos, ell, Real.cos_pi_div_six]
  simp [D₃]

variable {t : ℂ}

theorem θ_im (t : ℂ) : (θ t).im = ell * t.im := by simp [θ]

theorem c_ne (h : t.im ≠ 0) : c t ≠ 0 := by
  intro he
  have h₁ := Inversion.cos_norm (θ t)
  rw [show Complex.cos (θ t) = 0 from he, norm_zero, zero_pow (by decide)] at h₁
  have h₂ := Real.sinh_ne_zero.mpr (show (θ t).im ≠ 0 by
    rw [θ_im]
    exact mul_ne_zero ell_pos.ne' h)
  nlinarith [sq_pos_of_ne_zero h₂, sq_nonneg (Real.cos (θ t).re)]

theorem d_ne (h : t.im ≠ 0) : d t ≠ 0 := by
  apply mul_ne_zero two_ne_zero
  intro he
  have h₁ := Inversion.sin_norm (θ t)
  rw [he, norm_zero, zero_pow (by decide)] at h₁
  have h₂ := Real.sinh_ne_zero.mpr (show (θ t).im ≠ 0 by
    rw [θ_im]
    exact mul_ne_zero ell_pos.ne' h)
  nlinarith [sq_pos_of_ne_zero h₂, sq_nonneg (Real.sin (θ t).re)]

theorem d_neg (t : ℂ) : d (-t) = -d t := by simp [d, θ]

theorem param_neg (t : ℂ) : param (-t) = -param t := by
  simp [param, θ, Complex.tan_eq_sin_div_cos, neg_div]

theorem c_neg (t : ℂ) : c (-t) = c t := by simp [c, θ]

theorem d_param (h : t.im ≠ 0) : d t = 2 * c t * param t / D₃ := by
  have hc : Complex.cos (θ t) ≠ 0 := c_ne h
  unfold d c param
  rw [Complex.tan_eq_sin_div_cos]
  field_simp [D₃_ne]

theorem d_one_sub (h : t.im ≠ 0) : d (1-t) = c t * (1-param t) := by
  have hc : Complex.cos (θ t) ≠ 0 := c_ne h
  rw [d, show θ (1-t) = (ell : ℂ)-θ t by unfold θ; ring, Complex.sin_sub,
    sin_atom, cos_atom, c, param, Complex.tan_eq_sin_div_cos]
  field_simp

theorem d_one_add (h : t.im ≠ 0) : d (1+t) = c t * (1+param t) := by
  simpa only [sub_neg_eq_add, param_neg, c_neg] using d_one_sub
    (show (-t).im ≠ 0 by simpa using h)

theorem d_three (t : ℂ) : d (t+3) = 2*c t := by
  have hθ : θ (t+3) = θ t + (Real.pi : ℂ)/2 := by
    simp only [θ, ell, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  rw [d, hθ, Complex.sin_add_pi_div_two, c]

theorem d_two (h : t.im ≠ 0) : d (t+2) = c t * (3+param t)/D₃ := by
  have hθ : θ (t+2) = (θ t - (ell : ℂ)) + (Real.pi : ℂ)/2 := by
    simp only [θ, ell, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have hc : Complex.cos (θ t) ≠ 0 := c_ne h
  rw [d, hθ, Complex.sin_add_pi_div_two, Complex.cos_sub, cos_atom, sin_atom,
    c, param, Complex.tan_eq_sin_div_cos]
  field_simp [D₃_ne]
  linear_combination Complex.cos (θ t) * D₃_sq

theorem d_four (h : t.im ≠ 0) : d (t+4) = c t * (3-param t)/D₃ := by
  have hθ : θ (t+4) = (θ t + (ell : ℂ)) + (Real.pi : ℂ)/2 := by
    simp only [θ, ell, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have hc : Complex.cos (θ t) ≠ 0 := c_ne h
  rw [d, hθ, Complex.sin_add_pi_div_two, Complex.cos_add, cos_atom, sin_atom,
    c, param, Complex.tan_eq_sin_div_cos]
  field_simp [D₃_ne]
  linear_combination Complex.cos (θ t) * D₃_sq

theorem weight_d (t : ℂ) :
    weight ell t = (d t / D₃) / d (1-t) := by
  simp only [weight, wave, ite_eq_right ell_pos.ne', d, θ, Complex.ofReal_cos, cos_atom]
  ring

theorem param_m1 (h : t.im ≠ 0) : 1 - param t ≠ 0 := by
  intro e
  have h' : (1-t).im ≠ 0 := by simpa using h
  exact d_ne h' (by rw [d_one_sub h, e, mul_zero])

theorem param_p1 (h : t.im ≠ 0) : 1 + param t ≠ 0 := by
  intro e
  have h' : (1+t).im ≠ 0 := by simpa using h
  exact d_ne h' (by rw [d_one_add h, e, mul_zero])

theorem param_m3 (h : t.im ≠ 0) : 3 - param t ≠ 0 := by
  intro e
  have h' : (t+4).im ≠ 0 := by simpa using h
  exact d_ne h' (by rw [d_four h, e, mul_zero, zero_div])

theorem param_p3 (h : t.im ≠ 0) : 3 + param t ≠ 0 := by
  intro e
  have h' : (t+2).im ≠ 0 := by simpa using h
  exact d_ne h' (by rw [d_two h, e, mul_zero, zero_div])

theorem weight_forward (h : t.im ≠ 0) : weight ell t = forward (param t) := by
  rw [weight_d, d_one_sub h, d_param h, forward]
  field_simp [D₃_ne, c_ne h, param_m1 h]
  rw [D₃_sq]

theorem weight_reverse (h : t.im ≠ 0) : weight ell (-t) = forward (-param t) := by
  rw [weight_forward (by simpa using h), param_neg]

theorem weight_shifted (h : t.im ≠ 0) : weight ell (t+3) = shifted (param t) := by
  rw [weight_d, show 1-(t+3) = -(t+2) by ring, d_neg, d_two h, d_three, shifted]
  field_simp [D₃_ne, c_ne h, param_p3 h]

theorem weight_unshifted (h : t.im ≠ 0) : weight ell (-(t+3)) = shifted (-param t) := by
  rw [weight_d, show 1- -(t+3) = t+4 by ring, d_neg, d_four h, d_three, shifted,
    ← sub_eq_add_neg]
  field_simp [D₃_ne, c_ne h, param_m3 h]

theorem weight_next (h : t.im ≠ 0) : weight ell (t+4) = next (param t) := by
  rw [weight_d, show 1-(t+4) = -(t+3) by ring, d_neg, d_four h, d_three, next]
  field_simp [D₃_ne, c_ne h]
  rw [D₃_sq]
  ring

theorem weight_back (h : t.im ≠ 0) : weight ell (-(t+4)) = back (param t) := by
  have hθ : θ (1- -(t+4)) = -θ (1-t) + (Real.pi : ℂ) := by
    simp only [θ, ell, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  have hd : d (1- -(t+4)) = d (1-t) := by
    rw [d, hθ, Complex.sin_add_pi, Complex.sin_neg, neg_neg]
    rfl
  rw [weight_d, hd, d_one_sub h, d_neg, d_four h, back]
  field_simp [D₃_ne, c_ne h, param_m1 h]
  rw [D₃_sq]
  ring

end Quench.Potts.Three.Spectral
end
