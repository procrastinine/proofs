module

public import Quench.Thermal.PointMode
public import Mathlib.Analysis.Fourier.Inversion

/-!
# Recovery of the continuous point response from absolutely summable modes
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

open scoped FourierTransform ComplexConjugate

theorem fourier_even_cos {f : ℝ → ℝ} (hi : Integrable f) (he : ∀ r, f (-r) = f r) (ξ : ℝ) :
    𝓕 (fun r => (f r:ℂ)) ξ = ↑(∫ r, cos (2*π*ξ*r)*f r) := by
  let G (r : ℝ) := Complex.exp (↑(-2*π*r*ξ)*Complex.I) * (f r:ℂ)
  have hg : Integrable G := hi.ofReal.bdd_mul
    (show AEStronglyMeasurable (fun r : ℝ => Complex.exp (↑(-2*π*r*ξ)*Complex.I)) volume
      by fun_prop) (ae_of_all _ fun _ => (Complex.norm_exp_ofReal_mul_I _).le)
  have hr (r : ℝ) : G (-r) = conj (G r) := by
    simp [G,he,← Complex.exp_conj,map_ofNat]
  have h₁ (r : ℝ) : (G r).re = cos (2*π*ξ*r)*f r := by
    simp only [G,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.exp_ofReal_mul_I_re,show -2*π*r*ξ = -(2*π*ξ*r) by ring,cos_neg]
  have h₂ := integral_neg_eq_self G volume
  simp only [hr,integral_conj] at h₂
  rw [Real.fourier_real_eq_integral_exp_smul]
  change (∫ r, G r) = _
  apply Complex.ext
  · have h₃ := integral_re hg
    simp only [RCLike.re_to_complex,h₁] at h₃
    rw [Complex.ofReal_re,h₃]
  · have h₃ := congrArg Complex.im h₂
    rw [Complex.conj_im] at h₃
    rw [Complex.ofReal_im]
    linarith

theorem cosine_inversion {f g : ℝ → ℝ} (hi : Integrable f) (hc : Continuous f)
    (he : ∀ r, f (-r) = f r) (hj : Integrable g)
    (hg : ∀ κ, g κ = ∫ r, cos (κ*r)*f r) (r : ℝ) :
    (∫ κ, cos (r*κ)*g κ) = 2*π*f r := by
  let H (ξ : ℝ) := g (2*π*ξ)
  have hh : Integrable H :=
    (integrable_comp_mul_left_iff g (by positivity : 2*π ≠ 0)).mpr hj
  have hs (ξ : ℝ) : H (-ξ) = H ξ := by
    simp only [H,hg,mul_neg,neg_mul,cos_neg]
  have ht : 𝓕 (Complex.ofReal ∘ f) = fun ξ => (H ξ:ℂ) := by
    ext1 ξ
    rw [Function.comp_def,fourier_even_cos hi he]
    exact congrArg Complex.ofReal (hg _).symm
  have hu := congrFun ((Complex.continuous_ofReal.comp hc).fourierInv_fourier_eq
    hi.ofReal (by rw [ht]; exact hh.ofReal)) r
  rw [ht,Real.fourierInv_eq_fourier_neg,fourier_even_cos hh hs,Function.comp_apply] at hu
  have hv := Complex.ofReal_injective hu
  let G (κ : ℝ) := cos (r*κ)*g κ
  have ha : (∫ ξ, G (2*π*ξ)) = f r := by
    refine Eq.trans ?_ hv
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    dsimp only [G,H]
    rw [show 2*π* -r*ξ = -(r*(2*π*ξ)) by ring,cos_neg]
  rw [Measure.integral_comp_mul_left,abs_of_pos (by positivity),smul_eq_mul] at ha
  rw [← ha,mul_inv_cancel_left₀ (by positivity)]

theorem point_inverse {x t : ℝ} (hx : 0 < x) (hx' : 2*x < 1)
    (hi : Integrable (fun κ => profile x (κ,t))) (r : ℝ) :
    (∫ κ, cos (r*κ)*profile x (κ,t)) = 2*π*pointProfile x (r,t) :=
  cosine_inversion (point_integrable hx (by linarith) t)
    ((point_continuous hx hx').comp (continuous_id.prodMk continuous_const))
    (fun u => point_even x u t) hi (fun κ => (point_fourier hx (by linarith) κ t).2) r

end Quench.Thermal
end
