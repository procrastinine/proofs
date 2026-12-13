module

public import Mbl.Grain.Arm

/-!
# Contact estimate for a bath and a free arm

In a basis of energy eigenvectors, Y is the part of an operator that
takes the chosen subspace out of itself. Position zero is the bath
contact. At positive positions one applies a lowering operator to the
occupied component of the next site. P selects the initial bath vector
and a growing interval of empty sites.
-/

@[expose] public section

noncomputable section

namespace Mbl.Grain

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {b : HilbertBasis ι ℂ E} {ω : ι → ℝ} {Y X P : ℕ → E →L[ℂ] E} {Q : E →L[ℂ] E} {R M : ℝ}

/-- The lower bound does not depend on the number of bath levels or
on how close the energy levels of the full system get to one another. -/
theorem contact (a : Arm b ω Y M) (hR : 0 < R) (hM : 66*M ≤ R)
    (h₀ : Above b ω R (Y 0)) (h₁ : Above b ω R (Y 1))
    (hQ : ‖Q‖ ≤ 1) (hP : ∀ j, ‖P (j+1)‖ ≤ 1) (hX : ∀ j, ‖X j‖ ≤ 1)
    (hy : ∀ j, Y (j+1) = (1-Q) * X j * Q)
    (hstep : ∀ j, star (P j) * P j = star (P (j+1)) * P (j+1) +
      star (P (j+1) * X j) * (P (j+1) * X j))
    (m : ℕ) :
    let r := 33*M/R
    ‖P 0 * Q‖ - r * ‖Y 0‖ / (1 - Real.sqrt 2 * r) ≤ Real.sqrt 2 ^ m * ‖P m * Q‖ := by
  have hb : ∀ j, ‖Y j‖ ≤ max ‖Y 0‖ ‖1-Q‖ := by
    intro j
    cases j with
    | zero => exact le_max_left _ _
    | succ j =>
      rw [hy, mul_assoc]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (contract (hX j) hQ)).trans (le_max_right _ _))
  have hm := (norm_nonneg _).trans (a.smallLeft 0)
  have hs : 33 / (2*R) * M ≤ 1/4 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hx : ∀ j, leakage Q (X j) ≤ ‖Y (j+1)‖ := by
    intro j
    rw [hy]
    exact le_rfl
  dsimp only
  rw [show 33*M/R = 2 * (33/(2*R)*M) by ring]
  exact vacuum_transfer hQ hP hX hstep (fun j => norm_nonneg (Y j))
    hb (by positivity) hs (a.recurrence hR h₀ h₁) hx m

end Mbl.Grain
