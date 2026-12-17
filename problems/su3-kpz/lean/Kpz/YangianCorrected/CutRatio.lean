import Kpz.YangianCorrected.Severing

/-!
# Stability of the step quotient under a common approximate factor

For complex perturbations the individual interval matrices can lose
unitarity. We therefore work on a fixed disc where the inverse is
analytic and has norm at most two.
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Symmetric
open Ring Metric

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

omit [NormedAlgebra ℂ A] in
lemma near_inverse {X : A} (h : ‖X - 1‖ ≤ 1/2) :
    IsUnit X ∧ ‖inverse X‖ ≤ 2 := by
  have hu : IsUnit X := by
    have h' : ‖1 - X‖ < 1 := by rw [norm_sub_rev]; linarith
    simpa only [Units.val_oneSub,sub_sub_self] using (Units.oneSub _ h').isUnit
  have hm := (norm_mul_le (X-1) (inverse X)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [sub_mul,mul_inverse_cancel _ hu,one_mul,norm_sub_rev] at hm
  have ht := norm_le_norm_sub_add (inverse X) 1
  rw [norm_one] at ht
  exact ⟨hu,by linarith⟩

omit [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A] in
lemma quotient_estimate {X Y U V W : A} {ε : ℝ}
    (hy : IsUnit Y) (hv : IsUnit V) (h₁ : ‖inverse Y‖ ≤ 2)
    (h₂ : ‖U * inverse V‖ ≤ 4)
    (hx : ‖X - U * W‖ ≤ ε) (he : ‖Y - V * W‖ ≤ ε) :
    ‖X * inverse Y - U * inverse V‖ ≤ 10 * ε := by
  have hc : X * inverse Y - U * inverse V =
      (X - U * W + U * inverse V * (V * W - Y)) * inverse Y := by
    rw [mul_sub,← mul_assoc _ V W,mul_assoc U (inverse V),inverse_mul_cancel _ hv,
      mul_one,← add_sub_assoc,sub_add_cancel,sub_mul,mul_assoc _ Y,mul_inverse_cancel _ hy,mul_one]
  rw [hc]
  have hp : 0 ≤ ε := le_trans (norm_nonneg _) he
  rw [norm_sub_rev] at he
  refine (norm_mul_le ..).trans ((mul_le_mul ((norm_add_le ..).trans
    (add_le_add hx ((norm_mul_le ..).trans (mul_le_mul h₂ he (norm_nonneg _)
      (by norm_num))))) h₁ (norm_nonneg _) (by positivity)).trans_eq (by ring))

end Kpz.Yangian.Corrected.Symmetric
