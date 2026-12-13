module

public import Quench.Three.Fusion.Envelope

/-!
# Vertical growth of the crossed transfer

The bulk factor may be small near the outer points ±5/2. On the
central strip and at heights at least one away from the real axis,
the inverse factor has a common exponential estimate.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Real Inversion

variable (β : Bulk ell) {t : ℂ}

theorem ratio_inv_bound (h : 1 ≤ |t.im|) :
    (‖ratio t‖⁻¹)^2 ≤ exp (4 * (1+|t.im|)) := by
  have hl : 1 ≤ ‖d (t+3/2)‖ := d_lower (by simpa using h)
  have hu : ‖d (t+1/2)‖ ≤ exp (2 * (1+|t.im|)) := by simpa using d_envelope (t+1/2)
  rw [ratio, norm_div, inv_div, show (4:ℝ) * (1+|t.im|) =
    2 * (1+|t.im|) + 2 * (1+|t.im|) by ring, exp_add, ← sq]
  exact pow_le_pow_left₀ (by positivity) ((div_le_self (norm_nonneg _) hl).trans hu) _

theorem normW_one_lower (h : 1 ≤ |t.im|) : 1 ≤ ‖normW t-1‖ := by
  rw [normW_d_one, norm_neg, norm_mul]
  exact one_le_mul_of_one_le_of_one_le (d_lower (by simpa using h)) (d_lower (by simpa using h))

def verticalZone (t : ℂ) := t ∈ strip ∨ (1/2 ≤ t.re ∧ t.re ≤ 5/2 ∧ 1 ≤ |t.im|)

theorem Q_envelope : ∃ A : ℝ, 0 ≤ A ∧ ∀ t, verticalZone t →
    ‖Q β t‖⁻¹ ≤ exp (A * (1+|t.im|)) := by
  obtain ⟨A,hA,H⟩ := P_upper β
  refine ⟨A+4, by positivity, fun t ht => ?_⟩
  rw [add_mul, exp_add]
  rcases ht with h | ⟨hl,hr,h⟩
  · rw [Q_central β h, norm_div, norm_pow, inv_div]
    exact ((div_le_self (norm_nonneg _) (one_le_pow₀ (normW_lower h))).trans (H t h)).trans
      (le_mul_of_one_le_right (exp_pos _).le (one_le_exp_iff.mpr (by positivity)))
  rcases le_total t.re (3/2) with he | he
  · have hp : t-1 ∈ strip := by simp [strip,abs_le]; constructor <;> linarith
    rw [Q_middle_eq β hl he, norm_mul, norm_pow, mul_inv, ← inv_pow]
    exact mul_le_mul ((inv_le_one_of_one_le₀ (P_lower β hp)).trans
      (one_le_exp_iff.mpr (by positivity))) (ratio_inv_bound h) (by positivity) (by positivity)
  have hp : t-2 ∈ strip := by simp [strip,abs_le]; constructor <;> linarith
  rw [Q_outer_eq β he, norm_mul, norm_div, norm_pow, norm_pow, mul_inv, inv_div, ← inv_pow]
  refine mul_le_mul ?_ (ratio_inv_bound h) (by positivity) (by positivity)
  refine (div_le_self (norm_nonneg _) (one_le_pow₀
    (normW_one_lower (by simpa using h)))).trans ?_
  simpa using H _ hp

theorem C_envelope : ∃ A : ℝ, 0 ≤ A ∧ ∀ {n : ℕ} (L : Level n) (t : ℂ),
    verticalZone t → ‖L.C β t‖ ≤ exp (n * (A * (1+|t.im|))) := by
  obtain ⟨A,hA,H⟩ := Q_envelope β
  refine ⟨128+A, by positivity, fun {n} L t h => ?_⟩
  rw [Level.C, norm_mul, parityFactor_norm, one_mul, norm_div, norm_pow, div_eq_mul_inv, ← inv_pow, add_mul, mul_add,
    exp_add, exp_nat_mul (A * (1+|t.im|))]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) (H t h) _) (by positivity) (by positivity)
  simpa using L.V_envelope (t+7/2)

end Quench.Potts.Three.Spectral
end
