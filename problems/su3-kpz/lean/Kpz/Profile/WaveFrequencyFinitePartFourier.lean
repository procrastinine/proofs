module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Cosine inversion for even Schwartz tests

We use cycles in the Fourier variable. Subtracting the value at zero
puts the transform in a form that can be integrated against the
frequency law and against its homogeneous tail.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Filter SchwartzMap FourierTransform

namespace Kpz.Profile.Frequency.FinitePart

/-- A Schwartz density has all nonnegative absolute moments, also
after passing from cycles to angular frequency. -/
theorem integrable_moment (g : 𝓢(ℝ, ℝ)) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun ξ : ℝ => |g ξ| * |2*π*ξ| ^ p) := by
  have hi := (((g.integrable (μ := volume)).norm).add
    (g.integrable_pow_mul volume ⌈p⌉₊)).const_mul (|2*π|^p)
  apply hi.mono' (by fun_prop)
  filter_upwards with ξ
  have hx : |ξ|^p ≤ 1 + |ξ|^⌈p⌉₊ := by
    rcases le_total |ξ| 1 with he|he
    · exact (Real.rpow_le_one (abs_nonneg _) he hp).trans (le_add_of_nonneg_right (by positivity))
    · have hu := Real.rpow_le_rpow_of_exponent_le he (Nat.le_ceil p)
      rw [Real.rpow_natCast] at hu
      exact hu.trans (le_add_of_nonneg_left zero_le_one)
  rw [Real.norm_of_nonneg (by positivity),abs_mul (2*π) ξ,
    Real.mul_rpow (abs_nonneg (2*π)) (abs_nonneg ξ)]
  simp only [Pi.add_apply,Real.norm_eq_abs]
  linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ |g ξ| * |2*π|^p by positivity)]

private theorem cosine_inverse (H : 𝓢(ℝ,ℝ)) (he : Function.Even H) (u : ℝ) :
    let f := 𝓕 (H.postcompCLM Complex.ofRealCLM)
    (∫ ξ : ℝ, (f ξ).re * cos (u*(2*π*ξ))) = H u := by
  intro f
  let P (v ξ : ℝ) := f ξ * Complex.exp (((2*π*ξ*v:ℝ) : ℂ) * Complex.I)
  have hi (v : ℝ) : Integrable (P v) := by
    apply (f.integrable (μ := volume)).norm.mono' (by unfold P; fun_prop)
    exact .of_forall fun ξ => by simp only [P,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,le_refl]
  have h (v : ℝ) : ∫ ξ, P v ξ = (H v : ℂ) := by
    have hh := DFunLike.congr_fun (fourierInv_fourier_eq (F := 𝓢(ℝ,ℂ))
      (H.postcompCLM Complex.ofRealCLM)) v
    rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,
      Real.fourier_real_eq_integral_exp_smul] at hh
    simpa only [P,f,neg_mul,mul_neg,neg_neg,smul_eq_mul,mul_comm (Complex.exp _),
      SchwartzMap.postcompCLM_apply,Complex.ofRealCLM_apply] using hh
  have hv := (hi u).add (hi (-u))
  have ha := Complex.reCLM.integral_comp_comm hv
  simp only [Pi.add_apply] at ha
  rw [integral_add (hi _) (hi _),h,h,he] at ha
  have hb (ξ : ℝ) : Complex.reCLM (P u ξ + P (-u) ξ) =
      2 * ((f ξ).re * cos (u*(2*π*ξ))) := by
    simp only [P, Complex.reCLM_apply, Complex.add_re, Complex.mul_re, mul_neg,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
      mul_comm u]
    ring
  simp only [hb, integral_const_mul, Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re] at ha
  linarith only [ha]

theorem cosine_representation (H : 𝓢(ℝ,ℝ)) (he : Function.Even H) (h₀ : H 0 = 0) :
    ∃ g : 𝓢(ℝ,ℝ), ∀ u : ℝ, H u = ∫ ξ, g ξ * (1 - cos (u*(2*π*ξ))) := by
  let g := (𝓕 (H.postcompCLM Complex.ofRealCLM)).postcompCLM Complex.reCLM
  have h (u : ℝ) : (∫ ξ, g ξ * cos (u*(2*π*ξ))) = H u := cosine_inverse H he u
  have hz : (∫ ξ, g ξ) = 0 := by simpa [h₀] using h 0
  refine ⟨-g,fun u => ?_⟩
  have hi : Integrable (fun ξ => g ξ * cos (u*(2*π*ξ))) :=
    (g.integrable (μ := volume)).mul_bdd (c := 1) (by fun_prop)
      (.of_forall fun ξ => by simpa only [Real.norm_eq_abs] using abs_cos_le_one (u*(2*π*ξ)))
  simp_rw [show ∀ ξ, (-g) ξ * (1 - cos (u*(2*π*ξ))) = g ξ * cos (u*(2*π*ξ)) - g ξ from
    fun ξ => by rw [neg_apply]; ring]
  rw [integral_sub hi g.integrable,h,hz,sub_zero]

end Kpz.Profile.Frequency.FinitePart
