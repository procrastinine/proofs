import Kpz.Profile.ScatterGapCharge
import Kpz.Profile.ScatterGapContraction

/-!
# Exponential decay of the paired adjoint channel

The rate is uniform up to and including the fusion point. Its only
dependence on the rectangular width and the rapidity is through
the inverse square of their combined scale.
-/

noncomputable section

open Matrix Kpz.Rows
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

open Cut Gap RectangleModule

/-- The decay exponent in units of the shifted half-width is independent
of the number of colours, the height, and the rapidity. -/
theorem RectangleModule.paired_decay {d a s : ℕ} [NeZero d] {ι : Type}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (R : RectangleModule ι d a s)
    (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s) (u t : ℝ) (ht : |t| ≤ 1)
    (q : Matrix (Fin d) (Fin d) ℂ) (htq : trace q = 0) (l : ℕ) :
    normalizedHS ((averageChannel (R.pairedAsGate ha₀ ha hs u t ht))^[l] (R.pairCharge q)) ≤
      d^3 * (4 * halfWidth a s) * ‖q‖ *
        Real.exp (-(l:ℝ) / (10048 * (halfWidth a s + |u|)^2)) := by
  have h := (R.paired_quadratic ha₀ ha hs ht u).charge (R.chargeTensor_covariant ha u)
    (by have := width_ge_one ha₀ hs; linarith) (R.chargeTensor_size ha) q l
  rw [R.chargeTensor_contract htq, Gap.denominator,
    show ∀ x : ℝ, 2 * (1256 * (2*x)^2) = 10048*x^2 by intro; ring] at h
  exact h

/-- The averaged channel has a uniform adjoint gap throughout the closed strip. -/
theorem paired_gap (d : ℕ) [NeZero d] :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (a s : ℕ)
        (R : RectangleModule ι d a s) (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s)
        (u t : ℝ) (ht : |t| ≤ 1) (q : Matrix (Fin d) (Fin d) ℂ) (_htq : trace q = 0) (l : ℕ),
        normalizedHS ((averageChannel (R.pairedAsGate ha₀ ha hs u t ht))^[l] (R.pairCharge q)) ≤
          C * s * ‖q‖ * Real.exp (-(l:ℝ) * c / ((s:ℝ) + |u|)^2) := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  refine ⟨(d:ℝ)^3 * 4 * (d+1), (10048 * ((d:ℝ)+1)^2)⁻¹, by positivity, by positivity, ?_⟩
  intro ι _ _ _ a s R ha₀ ha hs u t ht q htq l
  have hp : 0 < halfWidth a s := lt_of_lt_of_le zero_lt_one (width_ge_one ha₀ hs)
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  refine (R.paired_decay ha₀ ha hs u t ht q htq l).trans (mul_le_mul ?_ ?_
    (Real.exp_pos _).le (by positivity))
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← mul_assoc, mul_assoc ((d:ℝ)^3 * 4)]
    exact mul_le_mul_of_nonneg_left (halfWidth_bound ha hs) (by positivity)
  rw [Real.exp_le_exp,← div_eq_mul_inv,div_div, mul_assoc (10048:ℝ),← mul_pow,
    neg_div,neg_div,neg_le_neg_iff]
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
  gcongr
  nlinarith only [halfWidth_bound ha hs,mul_nonneg hd.le (abs_nonneg u)]

end Kpz.Profile.Scatter
