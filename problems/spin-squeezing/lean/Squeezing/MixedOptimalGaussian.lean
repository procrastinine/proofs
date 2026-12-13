module

public import Squeezing.MixedOptimalFloor
public import Squeezing.MixedNoiseThreshold

@[expose] public section

/-!
# The optimal curvature cost in the Gaussian crossover

A common Gaussian angle of variance at least $c(N-1)x^2$ adds a
multiple of the squared shear to the attenuated initial determinant.
The resulting all-time lower bound retains the intrinsic curvature
term when $c$ is of order $N^{-2/3}$.
-/

noncomputable section
namespace Squeezing.Mixed.Optimal

open MixedNoise ChainOperators Exchange CollectiveTraces OAT CubicTime Filter
open scoped NNReal Topology

variable {n : ℕ} {p x q c : ℝ} {d : ℝ≥0}

theorem surviving (n : ℕ) (p x : ℝ) {d c : ℝ} (hc : 0 ≤ c)
    (hd : c*((n:ℝ)+1)*x^2 ≤ d) :
    Real.exp (-d)*determinant n p x + c*MixedNoise.shear n p x d^2 ≤ det n p x d := by
  have hd' : 0 ≤ d := le_trans (by positivity) hd
  have hu : c*((n:ℝ)+1)*Real.sin x^2 ≤ d := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x:=x)) 2
    rw [sq_abs,sq_abs] at hu
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans hd
  unfold det determinant MixedNoise.shear MixedNoise.excess Mixed.shear Mixed.excess
  rw [mul_pow (attenuation _),attenuation_sq]
  linear_combination (((n:ℝ)+1)*p^2)*angular_loss n x hd' +
    (((n:ℝ)+1)*p^2*Real.exp (-d)*(Real.cos x^n)^2)*hu +
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd')

theorem trial_lower (n : ℕ) (hp : 0 < p) (hp' : p ≤ 1) (x : ℝ) :
    floor n p * polarization n p x^2 * (1+Mixed.shear n p x^2) ≤ determinant n p x := by
  have ht := axis n hp hp' x (scale_unit (Mixed.shear n p x))
  rw [axis_value,le_div_iff₀ (by positivity)] at ht
  exact ht

def mixedTerm (n : ℕ) (p c : ℝ) := (1-c)*floor n p + c/p^2

def noisyFloor (n : ℕ) (p c : ℝ) := mixedTerm n p c/(1+p^2*mixedTerm n p c)

theorem term_nonnegative (n : ℕ) (hp : 0 < p) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    0 ≤ mixedTerm n p c :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hc') (floor_nonnegative hp n))
    (div_nonneg hc (sq_nonneg _))

theorem contrast_upper (n : ℕ) (p x : ℝ) (d : ℝ≥0) :
    MixedNoise.contrast n p x d ^ 2 ≤ p^2 := by
  have hu := contrast_bound n x
  rw [MixedNoise.contrast,polarization,mul_pow,mul_pow,attenuation_sq]
  exact (mul_le_of_le_one_left (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr d.2))).trans (mul_le_of_le_one_right (sq_nonneg _) hu)

theorem noisy_trial (n : ℕ) (hp : 0 < p) (hp' : p ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : c*((n:ℝ)+1)*x^2 ≤ (d:ℝ)) :
    mixedTerm n p c * MixedNoise.contrast n p x d ^ 2 * (1+MixedNoise.shear n p x d^2) ≤ det n p x d := by
  have h0 := floor_nonnegative hp n
  have h1 := sub_nonneg.mpr hc'
  have hs : Real.exp (-(d:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr d.2)
  have hh : MixedNoise.shear n p x d^2 ≤ Mixed.shear n p x^2 := by
    rw [MixedNoise.shear,mul_pow,attenuation_sq]
    exact mul_le_of_le_one_left (sq_nonneg _) hs
  have hX : (1-c)*floor n p*MixedNoise.contrast n p x d^2*(1+MixedNoise.shear n p x d^2) ≤
      (1-c)*Real.exp (-(d:ℝ))*determinant n p x := by
    rw [MixedNoise.contrast,mul_pow,attenuation_sq]
    linear_combination ((1-c)*Real.exp (-(d:ℝ)))*trial_lower n hp hp' x +
      ((1-c)*floor n p*Real.exp (-(d:ℝ))*polarization n p x^2)*hh
  have hY : MixedNoise.contrast n p x d^2 ≤
      p^2*Real.exp (-(d:ℝ))*determinant n p x := by
    rw [MixedNoise.contrast,polarization,mul_pow,mul_pow,attenuation_sq]
    linear_combination p^2*Real.exp (-(d:ℝ))*pure_floor n (pow_le_one₀ hp.le hp') x
  have hZ := contrast_upper n p x d
  have he : c/p^2*p^2 = c := div_mul_cancel₀ _ (by positivity)
  rw [mixedTerm]
  linear_combination hX + c/p^2*hY + (c/p^2*MixedNoise.shear n p x d^2)*hZ +
    surviving n p x hc hd +
    (Real.exp (-(d:ℝ))*determinant n p x + MixedNoise.shear n p x d^2)*he

theorem noisy_axis (n : ℕ) (hp : 0 < p) (hp' : p ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : c*((n:ℝ)+1)*x^2 ≤ (d:ℝ))
    {u v : ℝ} (he : u^2+v^2 = 1) :
    noisyFloor n p c * MixedNoise.contrast n p x d^2 ≤
      (1+MixedNoise.excess n p x d)*u^2 + 2*MixedNoise.shear n p x d*u*v + v^2 := by
  have hT := term_nonnegative n hp hc hc'
  have hA : 0 ≤ MixedNoise.excess n p x d := excess_nonneg n p x d.2
  have hD : 0 ≤ det n p x d := det_nonneg n (pow_le_one₀ hp.le hp') x d.2
  have hu := noisy_trial n hp hp' hc hc' hd
  have hf : det n p x d ≤ (2+MixedNoise.excess n p x d)*
      ((1+MixedNoise.excess n p x d)*u^2 + 2*MixedNoise.shear n p x d*u*v + v^2) := by
    rw [det,show 2+MixedNoise.excess n p x d = 1+(1+MixedNoise.excess n p x d) by ring]
    exact determinant_inequality he
  rw [noisyFloor,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < 2+MixedNoise.excess n p x d by positivity)
  have hh := mul_le_mul_of_nonneg_left (contrast_upper n p x d) (mul_nonneg hT hD)
  unfold det at hu hf hh
  linear_combination hu + (1+p^2*mixedTerm n p c)*hf + hh

theorem noisy_lower (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hd : c*((n:ℝ)+1)*x^2 ≤ (d:ℝ)) (hw : Witness (common d (state (n+2) p x)) q) :
    noisyFloor n p c ≤ q := by
  obtain ⟨hP,u,v,he,hr⟩ := (MixedNoise.witness_iff (signs _ hp.le hp')).mp hw
  exact le_of_mul_le_mul_right ((noisy_axis n hp hp' hc hc' hd he).trans hr)
    (sq_pos_of_ne_zero hP)

theorem sample_lower (hp : 0 < p) (hp' : p ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hw : Witness (sample n p x c) q) : noisyFloor n p c ≤ q := by
  apply noisy_lower hp hp' hc hc' _ hw
  rw [variance_eq n hc,particles]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hc) (sq_nonneg _)

end Squeezing.Mixed.Optimal
