module

public import Kpz.Profile.WaveSquareStep

/-!
# A cubic remainder in the increment of the mean

The colour trace of the linear correction averages to zero. Before
averaging, the quadratic part consists of two insertions with the same
noise and one commutator containing the first variation of the
projection. The error is uniform in terms of the norms of both paths.
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.UniformColour.Certificate.Square.Cauchy

variable {R : Type*} [NormedRing R] {A B T U V D : R} {h M : ℝ}

def increment (A U V : R) := A - (1+U)*A*(1-V)

def quadratic (B D U V T : R) := B*V-U*B+T*B*T+(D*T-T*D)

lemma increment_unit (A : R) (X : Rˣ) :
    increment A (↑X-1) (1-↑X⁻¹) = A-↑X*A*↑X⁻¹ := by
  rw [increment,add_sub_cancel,sub_sub_cancel]

lemma increment_error (A B D U V T : R) :
    increment A U V - quadratic B D U V T =
      (U-T)*B*V + T*B*(V-T) + (A-B-D)*V + D*(V-T) +
      -((U-T)*(A-B)) + -(T*(A-B-D)) + U*(A-B)*V := by
  unfold increment quadratic
  noncomm_ring

private lemma pair {a b : R} {x y : ℝ} (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ y) :
    ‖a*b‖ ≤ x*y :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

private lemma plus {a b : R} {x y : ℝ} (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ y) :
    ‖a+b‖ ≤ x+y := (norm_add_le _ _).trans (add_le_add ha hb)

theorem variation_error (H : Bounds A B U V T h M) (v : Variation A B D h M) :
    ‖increment A U V - quadratic B D U V T‖ ≤ 38*h^3*M^6 := by
  have h₁ := triple H.forward H.second H.right
  have h₂ := triple H.linear H.second H.inverse
  have h₃ := pair v.remainder H.right
  have h₄ := pair v.term H.inverse
  have h₅ := (norm_neg _).trans_le (pair H.forward v.change)
  have h₆ := (norm_neg _).trans_le (pair H.linear v.remainder)
  have h₇ := triple H.left v.change H.right
  rw [increment_error]
  apply (plus (plus (plus (plus (plus (plus h₁ h₂) h₃) h₄) h₅) h₆) h₇).trans
  have h₀ := pow_nonneg H.step 3
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H.size (by decide : 3 ≤ 6)) h₀
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H.size (by decide : 4 ≤ 6)) h₀
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ H.size (by decide : 5 ≤ 6)) h₀
  linarith only [h₁,h₂,h₃]

lemma bottom_quadratic (B U V T : R) :
    quadratic B (bottomTerm B T) U V T =
      B*V-U*B+B*(T*T)+(T*B*T*B-B*(T*B*T)) := by
  unfold quadratic bottomTerm
  noncomm_ring

lemma side_quadratic (B U V T : R) :
    quadratic B (sideTerm B T) U V T =
      B*V-U*B+(T*T)*B+(B*(T*B*T)-T*B*T*B) := by
  unfold quadratic sideTerm
  noncomm_ring

end Kpz.Profile.UniformColour.Certificate.Square.Cauchy
