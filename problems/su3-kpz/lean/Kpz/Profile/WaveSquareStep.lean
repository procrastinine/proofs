module

public import Kpz.Profile.WaveSquarePeel

/-!
# First-order change of the conjugated projection

A short boundary product and its inverse have opposite linear terms.
The exact projection comparison bounds the error in the resulting
linear variation without differentiating either output path.
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.UniformColour.Certificate.Square.Cauchy

variable {R : Type*} [NormedRing R] {A B T U V D : R} {h M : ℝ}

def bottomTerm (B T : R) := B*T*(1-B)

def sideTerm (B T : R) := -((1-B)*T*B)

structure Bounds (A B U V T : R) (h M : ℝ) : Prop where
  size : 1 ≤ M
  step : 0 ≤ h
  first : ‖A‖ ≤ M
  second : ‖B‖ ≤ M
  left : ‖U‖ ≤ h*M
  right : ‖V‖ ≤ h*M
  linear : ‖T‖ ≤ h*M
  forward : ‖U-T‖ ≤ h^2*M
  inverse : ‖V-T‖ ≤ h^2*M

structure Variation (A B D : R) (h M : ℝ) : Prop where
  change : ‖A-B‖ ≤ 4*h*M^3
  term : ‖D‖ ≤ 4*h*M^3
  remainder : ‖A-B-D‖ ≤ 12*h^2*M^5

lemma triple {a b c : R} {p q r : ℝ} (ha : ‖a‖ ≤ p) (hb : ‖b‖ ≤ q) (hc : ‖c‖ ≤ r) :
    ‖a*b*c‖ ≤ p*q*r := by
  have hp := (norm_nonneg _).trans ha
  have hq := (norm_nonneg _).trans hb
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le a b).trans
    (mul_le_mul ha hb (norm_nonneg _) hp)) hc (norm_nonneg _) (mul_nonneg hp hq))

namespace Bounds

variable [NormOneClass R] (H : Bounds A B U V T h M)

include H

lemma before : ‖1-A‖ ≤ 2*M :=
  (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [H.size,H.first])

lemma after : ‖1-B‖ ≤ 2*M :=
  (norm_sub_le _ _).trans (by rw [norm_one]; linarith only [H.size,H.second])

omit [NormOneClass R] in
private lemma remainder_bound :
    4*h*M^3*(h*M)*(2*M) + (2*M)*(h^2*M)*(2*M) ≤ 12*h^2*M^5 := by
  have hh := H.step
  have hm : M^3 ≤ M^5 := pow_le_pow_right₀ H.size (by decide)
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg h)]

lemma bottom (he : A-B = A*V*(1-B)) :
    Variation A B (bottomTerm B T) h M := by
  have h₁ : ‖A‖ ≤ 2*M := by linarith only [H.size,H.first]
  have h₂ : ‖B‖ ≤ 2*M := by linarith only [H.size,H.second]
  have hD : ‖A-B‖ ≤ 4*h*M^3 := by
    rw [he]
    exact (triple h₁ H.right H.after).trans_eq (by ring)
  refine ⟨hD,(triple h₂ H.linear H.after).trans_eq (by ring),?_⟩
  rw [show A-B-bottomTerm B T = (A-B)*V*(1-B)+B*(V-T)*(1-B) by
    unfold bottomTerm
    calc
      _ = A*V*(1-B)-B*T*(1-B) := by rw [he]
      _ = _ := by noncomm_ring]
  exact (norm_add_le _ _).trans ((add_le_add (triple hD H.right H.after)
    (triple h₂ H.inverse H.after)).trans H.remainder_bound)

lemma side (he : A-B = -((1-A)*V*B)) :
    Variation A B (sideTerm B T) h M := by
  have h₂ : ‖B‖ ≤ 2*M := by linarith only [H.size,H.second]
  have hD : ‖A-B‖ ≤ 4*h*M^3 := by
    rw [he,norm_neg]
    exact (triple H.before H.right h₂).trans_eq (by ring)
  refine ⟨hD,?_,?_⟩
  · rw [sideTerm,norm_neg]
    exact (triple H.after H.linear h₂).trans_eq (by ring)
  rw [show A-B-sideTerm B T = (A-B)*V*B-(1-B)*(V-T)*B by
    unfold sideTerm
    calc
      _ = -((1-A)*V*B) - -((1-B)*T*B) := by rw [he]
      _ = _ := by noncomm_ring]
  exact (norm_sub_le _ _).trans ((add_le_add (triple hD H.right h₂)
    (triple H.after H.inverse h₂)).trans H.remainder_bound)

end Bounds

end Kpz.Profile.UniformColour.Certificate.Square.Cauchy

