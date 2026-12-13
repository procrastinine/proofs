module

public import Quench.Bethe.DensityTransform
public import Quench.Bethe.Cauchy
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Fourier.Convolution

/-!
# Fourier pairs for the real kernels and their products
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe

open MeasureTheory Set Real
open scoped ComplexConjugate


open FourierTransform

def promote (f : ℝ → ℝ) (x : ℝ) : ℂ := f x

/-- Both sides of a transform pair with frequency in turns. -/
structure RealPair (f g : ℝ → ℝ) : Prop where
  integral : Integrable f
  continuous : Continuous f
  dual : Integrable g
  transform : ∀ t, 𝓕 (promote f) t = ↑(g t)

variable {f g F G : ℝ → ℝ}

theorem RealPair.inverse (h : RealPair f F) (x : ℝ) : 𝓕⁻ (promote F) x = ↑(f x) := by
  have he : 𝓕 (promote f) = promote F := funext h.transform
  have ht : Integrable (𝓕 (promote f)) := he.symm ▸ (show Integrable (promote F) from h.dual.ofReal)
  rw [← he]
  exact (show Integrable (promote f) from h.integral.ofReal).fourierInv_fourier_eq
    ht ((Complex.continuous_ofReal.comp h.continuous).continuousAt)

theorem RealPair.flip (h : RealPair f F) (he : Function.Even f) (hc : Continuous F) :
    RealPair F f := by
  refine ⟨h.dual,hc,h.integral,fun x => ?_⟩
  have hh := h.inverse (-x)
  rwa [Real.fourierInv_eq_fourier_neg,neg_neg,he x] at hh

theorem RealPair.cosine (h : RealPair f F) (x : ℝ) :
    (∫ u, cos (2*π*u*x) * F u) = f x := by
  have hh := h.inverse x
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at hh
  simp_rw [show ∀ u : ℝ, -2*π*u*(-x) = 2*π*u*x by intro; ring,smul_eq_mul] at hh
  have hi : Integrable (fun u : ℝ => Complex.exp (↑(2*π*u*x)*Complex.I) * promote F u) :=
    (show Integrable (promote F) from h.dual.ofReal).bdd_mul (by fun_prop)
      (c := 1) (by filter_upwards with u; simp [Complex.norm_exp])
  have hr := integral_re hi
  rw [hh] at hr
  simpa only [RCLike.re_to_complex,promote,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero, Complex.exp_ofReal_mul_I_re] using hr

theorem density_pair : RealPair density density := by
  refine ⟨density_integrable,density_continuous,density_integrable,fun x => ?_⟩
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hh := density_fourier (-x)
  rw [density_neg] at hh
  refine Eq.trans ?_ hh
  apply integral_congr_ae
  filter_upwards with u
  rw [show -2*π*u*x=2*π*u*(-x) by ring,smul_eq_mul,mul_comm]
  rfl

theorem even_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : ℝ → V} (hp : Integrable p) (he : Function.Even p) :
    (∫ x, p x) = 2 • (∫ x in Ioi 0, p x) := by
  have ht := integral_comp_neg_Ioi 0 p
  simp_rw [he _ ,neg_zero] at ht
  rw [← integral_add_compl measurableSet_Ioi hp,compl_Ioi,← ht,two_smul]

/-- The transform of a real even kernel. -/
theorem even_cosine (hf : Integrable f) (he : Function.Even f) (x : ℝ) :
    𝓕 (promote f) x = ↑(2 * (∫ u in Ioi 0, cos (2*π*u*x) * f u)) := by
  let p := fun u : ℝ => Complex.exp (↑(-2*π*u*x)*Complex.I) * promote f u
  have hi : Integrable p :=
    (show Integrable (promote f) from hf.ofReal).bdd_mul (by fun_prop)
      (c := 1) (by filter_upwards with u; simp [Complex.norm_exp])
  have ht := integral_comp_neg_Ioi 0 p
  rw [neg_zero] at ht
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [smul_eq_mul]
  change (∫ x, p x) = _
  rw [← integral_add_compl measurableSet_Ioi hi,compl_Ioi,← ht,
    ← integral_add hi.integrableOn hi.comp_neg.integrableOn,
    ← integral_const_mul,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with u
  unfold p promote
  rw [show -2*π*-u*x = 2*π*u*x by ring,show -2*π*u*x = -(2*π*u*x) by ring, he u]
  apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Real.cos_neg,Real.sin_neg] <;> ring

end Quench.Bethe
end
