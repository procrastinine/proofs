module

public import Squeezing.MixedWitness
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

/-!
# The mixed covariance after a random common rotation

The even and odd binomial coefficients give separate estimates for
the two-site moments. Together they bound the determinant from below
at every angle, including near a revival.
-/

noncomputable section
namespace Squeezing.MixedNoise

def attenuation (d : ℝ) := Real.exp (-d/2)
def contrast (n : ℕ) (p x d : ℝ) := attenuation d * Mixed.polarization n p x
def shear (n : ℕ) (p x d : ℝ) := attenuation d * Mixed.shear n p x
def excess (n : ℕ) (p x d : ℝ) :=
  ((n:ℝ)+1)*p^2*(1-Real.exp (-(2*d))*Real.cos (2*x)^n)/2
def det (n : ℕ) (p x d : ℝ) := 1 + excess n p x d - shear n p x d ^ 2

theorem attenuation_sq (d : ℝ) : attenuation d^2 = Real.exp (-d) := by
  rw [attenuation,sq,←Real.exp_add,show -d/2 + -d/2 = -d by ring]

theorem attenuation_four (d : ℝ) : Real.exp (-d)^2 = Real.exp (-(2*d)) := by
  rw [sq,←Real.exp_add,show -d + -d = -(2*d) by ring]

theorem parity (n : ℕ) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (1-u)^n ≤ (1+(1-2*u)^n)/2 ∧ n*u*(1-u)^n ≤ (1-(1-2*u)^n)/2 := by
  have hv := sub_nonneg.mpr hu'
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hm := mul_nonneg (mul_nonneg hu hu) (pow_nonneg hv n)
    have hodd : 0 ≤ (1-(1-2*u)^n)/2 := le_trans (by positivity) ih.2
    constructor
    · rw [pow_succ,pow_succ]
      linear_combination (1-u)*ih.1 + u*hodd
    · rw [pow_succ,pow_succ,Nat.cast_succ]
      linear_combination u*ih.1 + (1-u)*ih.2 + hm

theorem zero_terms (n : ℕ) {u : ℝ} (_hu : 0 ≤ u) (hu' : u ≤ 1) :
    (1-u)^(n+1) + ((n:ℝ)+1)*u*(1-u)^n ≤ 1 := by
  have hv := sub_nonneg.mpr hu'
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ (1-u) (n+1),Nat.cast_succ]
    have hl := mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity)
      (mul_nonneg (sq_nonneg u) (pow_nonneg hv n))
    rw [pow_succ] at ih
    rw [pow_succ]
    linear_combination ih + hl

theorem pure_floor (n : ℕ) {p : ℝ} (hp : p^2 ≤ 1) (x : ℝ) :
    (Real.cos x^(n+1))^2 ≤ Mixed.determinant n p x := by
  let u := Real.sin x^2
  have hu : 0 ≤ u := sq_nonneg _
  have hc : Real.cos x^2 = 1-u := Real.cos_sq' _
  have hu' : u ≤ 1 := by linarith only [hc,sq_nonneg (Real.cos x)]
  have he : Real.cos (2*x) = 1-2*u := by rw [Real.cos_two_mul',hc]; ring
  have h₁ := (parity n hu hu').2
  have h₂ := zero_terms n hu hu'
  have h₃ := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ ((n:ℝ)+1)*u*(1-u)^n by have := sub_nonneg.mpr hu'; positivity)
  have ha : (Real.cos x^n)^2 = (1-u)^n := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,hc]
  have hb : (Real.cos x^(n+1))^2 = (1-u)^(n+1) := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,hc]
  rw [Mixed.determinant,Mixed.excess,Mixed.shear,he,mul_pow,ha,mul_pow,hb]
  rw [show Real.sin x^2 = u from rfl]
  linear_combination h₂ + h₃ + (((n:ℝ)+1)*p^2)*h₁

theorem gaussian_loss {d : ℝ} (hd : 0 ≤ d) :
    2 * Real.exp (-d) * d ≤ 1 - Real.exp (-(2*d)) := by
  have h := Real.self_le_sinh_iff.mpr hd
  rw [Real.sinh_eq] at h
  have h₁ : Real.exp (-d)*Real.exp d = 1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have h₂ : Real.exp (-d)*Real.exp (-d) = Real.exp (-(2*d)) := by
    rw [←sq,attenuation_four]
  linarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos (-d)).le,h₁,h₂]

theorem angular_loss (n : ℕ) (x : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    d * Real.exp (-d) * (Real.cos x^n)^2 ≤
      (1-Real.exp (-(2*d))*Real.cos (2*x)^n)/2 -
      Real.exp (-d)*((1-Real.cos (2*x)^n)/2) := by
  have hf : (Real.cos x^n)^2 ≤ (1+Real.cos (2*x)^n)/2 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,Real.cos_sq',Real.cos_two_mul',Real.cos_sq']
    rw [show 1-Real.sin x^2-Real.sin x^2 = 1-2*Real.sin x^2 by ring]
    exact (parity n (sq_nonneg _) (by linarith only [Real.cos_sq' x,sq_nonneg (Real.cos x)])).1
  have hg : 0 ≤ 1-Real.cos (2*x)^n := by
    apply sub_nonneg.mpr
    apply (le_abs_self _).trans
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
  have hh : 0 ≤ 1-Real.exp (-(2*d)) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have ht := mul_nonneg (sq_nonneg (1-Real.exp (-d))) hg
  rw [sub_sq,attenuation_four] at ht
  linear_combination ((Real.cos x^n)^2/2)*gaussian_loss hd +
    ((1-Real.exp (-(2*d)))/2)*hf + ht/4


theorem determinant_floor (n : ℕ) {p x d c : ℝ} (hp : p^2 ≤ 1)
    (hc : 0 ≤ c) (hd : c*((n:ℝ)+1)*x^2 ≤ d) :
    Real.exp (-d) * (Real.cos x^(n+1))^2 + c*shear n p x d^2 ≤ det n p x d := by
  have hd' : 0 ≤ d := le_trans (by positivity) hd
  have hu : c*((n:ℝ)+1)*Real.sin x^2 ≤ d := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x:=x)) 2
    rw [sq_abs,sq_abs] at hu
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans hd
  have hl := angular_loss n x hd'
  have hf := pure_floor n hp x
  unfold Mixed.determinant Mixed.excess Mixed.shear at hf
  unfold det shear excess Mixed.shear
  rw [mul_pow,attenuation_sq]
  linear_combination Real.exp (-d) * hf + (((n:ℝ)+1)*p^2) * hl +
    (((n:ℝ)+1)*p^2*Real.exp (-d)*(Real.cos x^n)^2)*hu +
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd'))

theorem axis_floor (n : ℕ) {p x d c u v : ℝ} (hp : p^2 ≤ 1)
    (hc : 0 ≤ c) (hd : c*((n:ℝ)+1)*x^2 ≤ d) (he : u^2+v^2 = 1) :
    c * (Real.exp (-d) * (Real.cos x^(n+1))^2) ≤
    (1+c) * ((1+excess n p x d)*u^2 + 2*shear n p x d*u*v + v^2) := by
  have hu : 0 ≤ d := le_trans (by positivity) hd
  have ht : Real.exp (-d) * (Real.cos x^(n+1))^2 ≤ 1 := by
    have h := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one x) (n:=n+1)
    have h' := pow_le_one₀ (pow_nonneg (abs_nonneg _) _) h (n:=2)
    rw [←abs_pow,sq_abs] at h'
    exact (mul_le_of_le_one_left (sq_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))).trans h'
  have hf := determinant_floor n hp hc hd
  unfold det at hf
  have hx : 0 ≤ Real.exp (-d) * (Real.cos x^(n+1))^2 := by positivity
  linear_combination ((1+c)*u^2)*hf +
    sq_nonneg ((1+c)*shear n p x d*u + v) +
    (c*v^2)*ht + u^2 * hx -
    (c*Real.exp (-d) * (Real.cos x^(n+1))^2)*he

end Squeezing.MixedNoise
