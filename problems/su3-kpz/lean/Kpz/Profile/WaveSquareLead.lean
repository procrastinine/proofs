module

public import Kpz.Profile.WaveSquareContract
public import Mathlib.Tactic.Module

/-!
# The two colour contractions in the drift

When the input multiplier preserves one half of the Laurent series, the
remaining product with the full matrix projection reduces to a product
with its trace. Reversing the two halves changes the sign of the cubic
commutator while leaving the correction of order d⁻² unchanged.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Cauchy

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] {d : ℕ}

def weight (d : ℕ) := ((d:ℂ)⁻¹)^2

def half (d : ℕ) := (1-weight d)/2

lemma contraction_scalar [NeZero d] (f : R) :
    contraction f (1:Colours d R) = (weight d-1) • (block d f * block d f) := by
  rw [contraction,av_one,mul_one,mul_one,map_mul,sub_smul,one_smul]
  rfl

def drift (f : R) (B : Colours d R) :=
  half d • (B*(block d f * block d f) + (block d f * block d f)*B)

def bottomLead (f : R) (B : Colours d R) :=
  drift f B + B * contraction f 1 +
    (contraction f B * B - B * contraction f B)

def sideLead (f : R) (B : Colours d R) :=
  drift f B + contraction f 1 * B +
    (B * contraction f B - contraction f B * B)

def principal (f b : R) := b*f*b*f - f*(b*f*b) + (1/2:ℂ) • (f*f*b - b*(f*f))

def small (d : ℕ) (f b : R) :=
  (weight d/2) • ((b*f-f*b)*f - f*(b*f-f*b))

private lemma left_av (f : R) (B : Colours d R) :
    av (contraction f B * B) =
      weight d • av (block d f * (B*block d f*B)) - (f*av B*f)*av B := by
  rw [contraction,sub_mul,smul_mul_assoc,map_sub,map_smul,av_left,
    mul_assoc (block d f) B,mul_assoc (block d f) (B*block d f)]
  rfl

private lemma right_av (f : R) (B : Colours d R) :
    av (B * contraction f B) =
      weight d • av ((B*block d f*B)*block d f) - av B*(f*av B*f) := by
  rw [contraction,mul_sub,mul_smul_comm,map_sub,map_smul,av_right,
    ← mul_assoc B (block d f*B),← mul_assoc B (block d f)]
  rfl

variable [NeZero d]

theorem bottom_av (f : R) (B : Colours d R) (hb : Inside B (block d f)) :
    av (bottomLead f B) = principal f (av B) + small d f (av B) := by
  have he : B*block d f*B = block d f*B := by
    rw [Inside,sub_mul,one_mul,sub_mul,sub_eq_zero] at hb
    exact hb.symm
  rw [bottomLead,map_add,map_sub,left_av,right_av,he,map_add,contraction_scalar,
    mul_smul_comm,map_smul,drift,map_smul,map_add]
  simp only [← map_mul (block d),av_left,av_right,half,principal,small,mul_sub,sub_mul,mul_assoc]
  module

theorem side_av (f : R) (B : Colours d R) (hb : Outside B (block d f)) :
    av (sideLead f B) = -(principal f (av B)) + small d f (av B) := by
  have he : B*block d f*B = B*block d f := by
    rw [Outside,mul_sub,mul_one,sub_eq_zero] at hb
    exact hb.symm
  rw [sideLead,map_add,map_sub,left_av,right_av,he,map_add,contraction_scalar,
    smul_mul_assoc,map_smul,drift,map_smul,map_add]
  simp only [← map_mul (block d),av_left,av_right,half,principal,small,mul_sub,sub_mul,mul_assoc]
  module

end Kpz.Profile.UniformColour.Certificate.Square.Cauchy

