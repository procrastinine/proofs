module

public import Kpz.Profile.WaveSquareAverage

/-!
# Mean of the quadratic response at one incoming mark

The first term is the contribution of the mean of the incoming
multiplier and its inverse. The remaining terms are evaluated against
the same random direction. The resulting expressions depend only on
the trace of the unperturbed projection.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Cauchy

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] {d : ℕ}

def bottomValue (f : R) (B : Colours d R) (x : Fin d → ℂ) :=
  drift f B + B * sandwich f 1 x + (sandwich f B x * B - B * sandwich f B x)

def sideValue (f : R) (B : Colours d R) (x : Fin d → ℂ) :=
  drift f B + sandwich f 1 x * B + (B * sandwich f B x - sandwich f B x * B)

lemma bottom_expand (f : R) (B : Colours d R) (x : Fin d → ℂ) :
    bottomValue f B x = drift f B + quadratic B (bottomTerm B (input f x)) 0 0 (input f x) := by
  rw [bottom_quadratic]
  simp only [bottomValue,sandwich,mul_zero,zero_mul,sub_self,zero_add,mul_one,add_assoc]

lemma side_expand (f : R) (B : Colours d R) (x : Fin d → ℂ) :
    sideValue f B x = drift f B + quadratic B (sideTerm B (input f x)) 0 0 (input f x) := by
  rw [side_quadratic]
  simp only [sideValue,sandwich,mul_zero,zero_mul,sub_self,zero_add,mul_one,add_assoc]

variable [NormedAlgebra ℝ R] [CompleteSpace R]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → Fin d → ℂ}

theorem bottom_average (h : UnitaryLaw μ X) (f : R) (B : Colours d R) :
    integrable (fun ω => bottomValue f B (X ω)) μ ∧
    average (fun ω => bottomValue f B (X ω)) μ = bottomLead f B := by
  have h₀ := integrable.const (μ:=μ) (drift f B)
  have h₁ := sandwich_integrable h f 1
  have h₂ := sandwich_integrable h f B
  refine ⟨(h₀.add (h₁.left B)).add ((h₂.right B).sub (h₂.left B)),?_⟩
  unfold bottomValue
  rw [average_add (h₀.add (h₁.left B)) ((h₂.right B).sub (h₂.left B)),
    average_add h₀ (h₁.left B),average_sub (h₂.right B) (h₂.left B),average_const,
    average_left h₁,average_right h₂,average_left h₂,average_sandwich h,average_sandwich h]
  rfl

theorem side_average (h : UnitaryLaw μ X) (f : R) (B : Colours d R) :
    integrable (fun ω => sideValue f B (X ω)) μ ∧
    average (fun ω => sideValue f B (X ω)) μ = sideLead f B := by
  have h₀ := integrable.const (μ:=μ) (drift f B)
  have h₁ := sandwich_integrable h f 1
  have h₂ := sandwich_integrable h f B
  refine ⟨(h₀.add (h₁.right B)).add ((h₂.left B).sub (h₂.right B)),?_⟩
  unfold sideValue
  rw [average_add (h₀.add (h₁.right B)) ((h₂.left B).sub (h₂.right B)),
    average_add h₀ (h₁.right B),average_sub (h₂.left B) (h₂.right B),average_const,
    average_right h₁,average_left h₂,average_right h₂,average_sandwich h,average_sandwich h]
  rfl

theorem bottom_response [NeZero d] (h : UnitaryLaw μ X) (f : R) (B : Colours d R)
    (hb : Inside B (block d f)) :
    (∫ ω, av (bottomValue f B (X ω)) ∂μ) = principal f (av B) + small d f (av B) := by
  obtain ⟨hi,he⟩ := bottom_average h f B
  rw [← av_average hi,he,bottom_av f B hb]

theorem side_response [NeZero d] (h : UnitaryLaw μ X) (f : R) (B : Colours d R)
    (hb : Outside B (block d f)) :
    (∫ ω, av (sideValue f B (X ω)) ∂μ) = -(principal f (av B)) + small d f (av B) := by
  obtain ⟨hi,he⟩ := side_average h f B
  rw [← av_average hi,he,side_av f B hb]

end Kpz.Profile.UniformColour.Certificate.Square.Cauchy
