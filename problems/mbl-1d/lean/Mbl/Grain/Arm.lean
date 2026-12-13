module

public import Mbl.Grain.PurePoint
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# From two contact operators to an arbitrarily long empty interval

Suppose that a subspace is preserved by the low frequencies of two
operators, one in the bath and one at the first site. The commutators
along a free arm have a three-term recurrence. It propagates the
frequency cutoff and bounds leakage on the entire ray. We then recover
a lower bound on vacuum weight at every distance.
-/

@[expose] public section

noncomputable section

namespace Mbl.Grain

open scoped InnerProductSpace

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {b : HilbertBasis ι ℂ E} {ω : ι → ℝ} {Y : ℕ → E →L[ℂ] E} {R M L : ℝ}

/-- Coefficients may vary along the ray. A nonzero forward coefficient
is needed to propagate the cutoff, but no quantitative inverse is used. -/
structure Arm (b : HilbertBasis ι ℂ E) (ω : ι → ℝ)
    (Y : ℕ → E →L[ℂ] E) (M : ℝ) where
  left : ℕ → ℂ
  center : ℕ → ℂ
  right : ℕ → ℂ
  forward : ∀ j, right j ≠ 0
  smallLeft : ∀ j, ‖left j‖ ≤ M
  smallCenter : ∀ j, ‖center j‖ ≤ M
  smallRight : ∀ j, ‖right j‖ ≤ M
  entries : ∀ j, HasEntries b ω (Y (j+1))
    (left j • Y j + center j • Y (j+1) + right j • Y (j+2))

namespace Arm

variable (a : Arm b ω Y M)
include a

theorem propagate (h₀ : Above b ω R (Y 0)) (h₁ : Above b ω R (Y 1)) :
    ∀ n, Above b ω R (Y n) := by
  suffices h : ∀ n, Above b ω R (Y n) ∧ Above b ω R (Y (n+1)) from fun n => (h n).1
  intro n
  induction n with
  | zero => exact ⟨h₀,h₁⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    intro i j hl
    have h := ih.2.commutator (a.entries n) i j hl
    simp only [add_apply, smul_apply,
      inner_add_right, inner_smul_right, ih.1 i j hl, ih.2 i j hl,
      mul_zero, add_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (a.forward n)

theorem recurrence (hR : 0 < R) (h₀ : Above b ω R (Y 0)) (h₁ : Above b ω R (Y 1))
    (n : ℕ) : ‖Y (n+1)‖ ≤ 33 / (2*R) * M * (‖Y n‖ + ‖Y (n+1)‖ + ‖Y (n+2)‖) := by
  refine (pure_point_filter hR (a.entries n) (a.propagate h₀ h₁ (n+1))).trans ?_
  rw [mul_assoc (33 / _), mul_add M, mul_add M]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply norm_add_le_of_le
  · apply norm_add_le_of_le <;> rw [norm_smul]
    · exact mul_le_mul_of_nonneg_right (a.smallLeft n) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right (a.smallCenter n) (norm_nonneg _)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (a.smallRight n) (norm_nonneg _)

theorem decay (hR : 0 < R) (h₀ : Above b ω R (Y 0)) (h₁ : Above b ω R (Y 1))
    (hb : ∀ j, ‖Y j‖ ≤ L) (hM : 66*M ≤ R) (n : ℕ) :
    ‖Y n‖ ≤ (33*M/R)^n * ‖Y 0‖ := by
  have hm := (norm_nonneg _).trans (a.smallLeft 0)
  have hs : 33 / (2*R) * M ≤ 1/4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  rw [show 33*M/R = 2 * (33/(2*R)*M) by ring]
  exact geometric_transfer (fun j => norm_nonneg (Y j)) hb (by positivity)
    hs (a.recurrence hR h₀ h₁) n

end Arm
end Mbl.Grain
