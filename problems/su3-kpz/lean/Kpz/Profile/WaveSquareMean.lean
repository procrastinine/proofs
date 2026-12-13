module

public import Kpz.Profile.WaveSquareBalance
public import Kpz.Profile.WaveSquareTwists

/-!
# Averaging the two initial increments

The constants of the affine multipliers cancel by the colour Ward
identity. The double commutators, being linear, are evaluated at
the averaged operator itself.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Cauchy

open Schur

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → R}

omit [NormedAlgebra ℂ R] in
lemma bracket_integrable (h : Integrable F μ) (Z : R) :
    Integrable (fun ω => bracket (F ω) Z) μ :=
  (h.mul_const Z).sub' (h.const_mul Z)

lemma bracket_integral (h : Integrable F μ) (Z : R) :
    (∫ ω, bracket (F ω) Z ∂μ) = bracket (∫ ω, F ω ∂μ) Z := by
  rw [bracket]
  simp only [bracket,integral_sub (h.mul_const Z) (h.const_mul Z),
    integral_mul_const_of_integrable h,integral_const_mul_of_integrable h]

variable [StarRing R]

lemma correction_average (h : Integrable F μ) (Z : R) (d : ℝ) :
    Integrable (fun ω => correction (F ω) Z d) μ ∧
    (∫ ω, correction (F ω) Z d ∂μ) = correction (∫ ω, F ω ∂μ) Z d := by
  have h₁ := bracket_integrable (bracket_integrable h Z) Z
  have h₂ := bracket_integrable (bracket_integrable h (star Z)) (star Z)
  refine ⟨(h₁.fun_add h₂).smul (1/(2*d^2):ℝ),?_⟩
  unfold correction
  rw [integral_smul,integral_add h₁ h₂,bracket_integral (bracket_integrable h Z),
    bracket_integral (bracket_integrable h (star Z)),bracket_integral h,bracket_integral h]



lemma remainder_average (h : Integrable F μ) (a b : ℂ) (Z : R) (he : (∫ ω,F ω ∂μ) = 0) :
    Integrable (fun ω => remainder a b Z (F ω)) μ ∧
    (∫ ω, remainder a b Z (F ω) ∂μ) = 0 := by
  have h₁ : Integrable (fun ω => b • bracket (F ω) (star Z)) μ :=
    (bracket_integrable h (star Z)).smul b
  have h₂ : Integrable (fun ω => a • bracket (F ω) Z) μ :=
    (bracket_integrable h Z).smul a
  refine ⟨(h₁.sub h₂).smul (2:ℂ),?_⟩
  unfold remainder
  rw [integral_smul,integral_sub h₁ h₂,integral_smul,integral_smul,bracket_integral h,
    bracket_integral h,he]
  simp [bracket]

variable [CompleteSpace R] [IsProbabilityMeasure μ]
  {n : ℕ} [NeZero n] {A : Ω → Colours n R}

theorem Twists.balance_average (ht : Twists A μ) (h : Moments A μ) (a b : ℂ)
    (Z : R) (hf : Integrable (fun ω => flow Z (reflect (av (A ω)))) μ) :
    (∫ ω, combined n a b Z (av (A ω)) ∂μ) =
      (∫ ω, flow Z (reflect (av (A ω))) ∂μ) +
      correction (∫ ω, reflect (av (A ω)) ∂μ) Z n := by
  have hi : Integrable (fun ω => reflect (av (A ω))) μ :=
    (h.av.smul (2:ℂ)).sub (integrable_const 1)
  obtain ⟨hj,hq⟩ := correction_average hi Z n
  obtain ⟨hk,hr⟩ := remainder_average h.defect a b Z (ht.idempotence h)
  simp_rw [balance]
  rw [integral_add (hf.fun_add hj) hk,integral_add hf hj,hq,hr,add_zero]

end Kpz.Profile.UniformColour.Certificate.Square.Cauchy
