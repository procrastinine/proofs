module

public import Quench.Bethe.Cosine
public import Quench.Rapidities.SmoothMoment

/-!
# Three transform identities for the critical scattering kernels
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe

open MeasureTheory Set Real
open scoped ComplexConjugate


open FourierTransform

variable {f g k p F G : ℝ → ℝ}

theorem RealPair.smooth (h : RealPair f F) :
    RealPair (smoothing f) (fun t => density t * F t) := by
  refine ⟨smoothing_integrable h.integral,(smoothing_diff h.integral).continuous,
    h.dual.bdd_mul (by fun_prop) (by filter_upwards with t; exact density_norm t),fun t => ?_⟩
  have hr := Real.fourier_mul_convolution_eq
    (show Integrable (promote f) from h.integral.ofReal)
    (show Integrable (promote density) from density_integrable.ofReal) t
  rw [h.transform,density_pair.transform,mul_comm,← Complex.ofReal_mul] at hr
  refine Eq.trans ?_ hr
  refine congrArg (fun g : ℝ → ℂ => 𝓕 g t) ?_
  ext1 x
  unfold promote smoothing MeasureTheory.convolution
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with u
  simp [mul_comm]

theorem RealPair.cos_integrable (h : RealPair f F) (x : ℝ) :
    Integrable (fun t => cos (2*π*t*x) * F t) :=
  h.dual.bdd_mul (by fun_prop) (c := 1)
    (by filter_upwards with t; rw [Real.norm_eq_abs]; exact abs_cos_le_one _)

theorem RealPair.subtract {h H : ℝ → ℝ}
    (hf : RealPair f F) (hg : RealPair g G) (hh : RealPair h H)
    (hk : RealPair k (fun t => H t + F t * G t)) (x : ℝ) :
    h x + (∫ y, f (x-y)*g y) = k x := by
  rw [hf.product hg,← hk.cosine,← hh.cosine]
  have hi : Integrable (fun t => cos (2*π*t*x) * (F t * G t)) := by
    have he := (hk.cos_integrable x).sub (hh.cos_integrable x)
    simpa only [Pi.sub_def,mul_add,add_sub_cancel_left] using he
  rw [← integral_add (hh.cos_integrable x) hi]
  simp_rw [mul_add]

/-- Fourier multipliers determining the dressed density and resolvent. -/
structure Dressing (ξ K P : ℝ → ℝ) where
  X : ℝ → ℝ
  Y : ℝ → ℝ
  Z : ℝ → ℝ
  bare : RealPair ξ X
  scattering : RealPair K Y
  auxiliary : RealPair P Z
  positive : ∀ t, 0 ≤ Y t
  first : ∀ t, X t = density t + Y t * density t
  second : ∀ t, X t * Z t = Y t

variable {ξ K P : ℝ → ℝ}

namespace Dressing

theorem dressed (h : Dressing ξ K P) (x : ℝ) :
    density x + (∫ y, K (x-y)*density y) = ξ x :=
  h.scattering.subtract density_pair density_pair (by rw [← funext h.first]; exact h.bare) x

theorem bare_eq (h : Dressing ξ K P) (x : ℝ) :
    density x + (∫ y, smoothing P (x-y)*ξ y) = ξ x := by
  apply h.auxiliary.smooth.subtract h.bare density_pair _ x
  convert h.bare using 1
  ext1 t
  rw [mul_assoc,mul_comm (h.Z t),h.second,mul_comm (density t)]
  exact (h.first t).symm

theorem resolvent_eq (h : Dressing ξ K P) (x : ℝ) :
    smoothing P x + (∫ y, smoothing P (x-y)*K y) = K x := by
  apply h.auxiliary.smooth.subtract h.scattering h.auxiliary.smooth _ x
  convert h.scattering using 1
  ext1 t
  have ht := h.second t
  rw [h.first,add_mul] at ht
  linear_combination ht

end Dressing

end Quench.Bethe
end
