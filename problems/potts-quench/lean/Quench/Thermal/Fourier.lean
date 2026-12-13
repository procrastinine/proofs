module

public import Quench.Thermal.Cylinder
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Fourier uniqueness with real cosine data

The spatial variable is a line and the thermal variable is a circle.
Reflection symmetry permits cosine measurements alone. On the line
we recover each point of continuity, including when the origin is
singular.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real FourierTransform ComplexConjugate

namespace Quench.Thermal

private theorem real_integral {μ : Measure ℝ} {F : ℝ → ℂ} {s : ℝ → ℝ}
    (hf : Integrable F μ) (hs : (∫ t, F (s t) ∂μ) = ∫ t, F t ∂μ)
    (he : ∀ t, F (s t) = conj (F t)) :
    (∫ t, F t ∂μ) = ↑(∫ t, (F t).re ∂μ) := by
  have hi := integral_re hf
  simp only [RCLike.re_to_complex] at hi
  simp only [he,integral_conj] at hs
  apply Complex.ext
  · rw [ofReal_re,hi]
  · rw [ofReal_im]
    have h := congrArg im hs
    rw [conj_im] at h
    linarith

theorem cosine_zero_ext {f : ℝ → ℝ} (hi : Integrable f) (he : ∀ t, f (-t) = f t)
    (hs : ∀ κ, (∫ t, Real.cos (κ*t) * f t) = 0)
    {t : ℝ} (hc : ContinuousAt f t) : f t = 0 := by
  let g (t : ℝ) := (f t : ℂ)
  have hg : Integrable g := hi.ofReal
  have hz : 𝓕 g = 0 := by
    ext1 ξ
    let κ := -2*π*ξ
    let F (u : ℝ) := exp (↑(κ*u)*I) * g u
    have hf : Integrable F := hg.bdd_mul
      (show AEStronglyMeasurable (fun u : ℝ => exp (↑(κ*u)*I)) volume by fun_prop)
      (ae_of_all _ fun _ => (norm_exp_ofReal_mul_I _).le)
    have hr (u) : F (-u) = conj (F u) := by
      simp [F,g,he,← exp_conj]
    have h := real_integral hf (s := Neg.neg) (integral_neg_eq_self F volume) hr
    have hre (u) : (F u).re = Real.cos (κ*u) * f u := by
      rw [show F u = exp (↑(κ*u)*I) * ↑(f u) by rfl,mul_re,ofReal_re,ofReal_im,mul_zero,
        sub_zero,exp_ofReal_mul_I_re]
    simp only [hre,hs,ofReal_zero] at h
    rw [Real.fourier_real_eq_integral_exp_smul,Pi.zero_apply,← h]
    apply integral_congr_ae
    refine ae_of_all _ fun u => ?_
    dsimp only
    rw [smul_eq_mul,show -2*π*u*ξ = κ*u by unfold κ;ring]
  have h := hg.fourierInv_fourier_eq (by rw [hz];exact integrable_zero _ _ _)
    (continuous_ofReal.continuousAt.comp hc)
  have h0 : 𝓕⁻ (0 : ℝ → ℂ) t = 0 := by
    simp [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
  rw [hz,h0] at h
  exact ofReal_eq_zero.mp h.symm

theorem integral_circle_reflect (F : ℝ → ℂ) :
    (∫ θ, F (2*π-θ) ∂circle) = ∫ θ, F θ ∂circle := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2*π) F (2*π)
  simpa only [sub_self,sub_zero,intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*π),circle]
    using h

theorem integer_harmonic {f : ℝ → ℝ} (hi : Integrable f circle)
    (hs : ∀ θ, f (2*π-θ) = f θ) (n : ℤ) :
    (∫ θ, exp (↑((n:ℝ)*θ)*I) * ↑(f θ) ∂circle) = ↑(coefficient f n.natAbs) := by
  let F (θ : ℝ) := exp (↑((n:ℝ)*θ)*I) * ↑(f θ)
  have hf : Integrable F circle := (hi.ofReal (𝕜 := ℂ)).bdd_mul
    (show AEStronglyMeasurable (fun θ : ℝ => exp (↑((n:ℝ)*θ)*I)) circle by fun_prop)
    (ae_of_all _ fun _ => (norm_exp_ofReal_mul_I _).le)
  have hr (θ) : F (2*π-θ) = conj (F θ) := by
    simp only [F,hs,map_mul,conj_ofReal]
    congr 1
    rw [mul_sub]
    apply Complex.ext
    · rw [conj_re,exp_ofReal_mul_I_re,exp_ofReal_mul_I_re,Real.cos_int_mul_two_pi_sub]
    · rw [conj_im,exp_ofReal_mul_I_im,exp_ofReal_mul_I_im,Real.sin_int_mul_two_pi_sub]
  refine (real_integral hf (s := fun θ => 2*π-θ) (integral_circle_reflect F) hr).trans ?_
  apply congrArg ofReal
  apply integral_congr_ae
  refine ae_of_all _ fun θ => ?_
  change (exp (↑((n:ℝ)*θ)*I) * ↑(f θ)).re = f θ * Real.cos (n.natAbs*θ)
  rw [mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,exp_ofReal_mul_I_re,mul_comm]
  rcases n with n|n
  · simp
  · simp
    left
    rw [show (-(1:ℝ) + -(n:ℝ))*θ = -(((n:ℝ)+1)*θ) by ring,Real.cos_neg]

theorem coefficient_zero_ext {f : ℝ → ℝ} (hc : Continuous f)
    (hs : ∀ θ, f (2*π-θ) = f θ) (hz : ∀ m, coefficient f m = 0) :
    ∀ θ ∈ Ioc 0 (2*π), f θ = 0 := by
  have _ : Fact (0 < 2*π) := ⟨by positivity⟩
  let g (θ : ℝ) := (f θ : ℂ)
  have he : g 0 = g (2*π) := by simpa [g] using congrArg ofReal (hs 0).symm
  let G : C(AddCircle (2*π),ℂ) :=
    ⟨AddCircle.liftIoc (2*π) 0 g,
      AddCircle.liftIoc_zero_continuous he (continuous_ofReal.comp hc).continuousOn⟩
  have hG (θ) (hθ : θ ∈ Ioc 0 (2*π)) : G θ = (f θ : ℂ) :=
    AddCircle.liftIoc_coe_apply (p := 2*π) (a := 0) (x := θ) (f := g) (by simpa using hθ)
  have hi : Integrable f circle := (hc.intervalIntegrable 0 (2*π)).1
  have hz' (n : ℤ) : fourierCoeff G n = 0 := by
    rw [fourierCoeff_eq_intervalIntegral G n 0,zero_add,intervalIntegral.integral_of_le (by positivity)]
    have hv := integer_harmonic hi hs (-n)
    rw [hz,ofReal_zero] at hv
    refine (congrArg ((1/(2*π)) • ·) ?_).trans (smul_zero _)
    refine Eq.trans ?_ hv
    apply setIntegral_congr_fun measurableSet_Ioc
    intro θ hθ
    dsimp only
    rw [hG θ hθ,fourier_coe_apply,smul_eq_mul]
    congr 2
    push_cast
    have hp : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  have ht : HasSum (fun i => fourierCoeff G i • fourier i) G :=
    hasSum_fourier_series_of_summable (f := G) (by
      rw [show fourierCoeff G = (fun _ => 0) by ext1 i;exact hz' i]
      exact summable_zero)
  simp only [hz',zero_smul] at ht
  have hzero := ht.unique hasSum_zero
  intro θ hθ
  apply ofReal_eq_zero.mp
  rw [← hG θ hθ,hzero]
  rfl

end Quench.Thermal
end
