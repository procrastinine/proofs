import Kpz.Profile.ScatterGapDecay

/-!
# Contracting the adjoint estimate with a physical probe

The normalization by the dimension of the register cancels between
the initial mass estimate and the final Hilbert–Schmidt norm.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.CurrentBound Kpz.Lax Kpz.LaxFamily Kpz.Rows
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]

lemma normalizedHS_op_le (A : Matrix ι ι ℂ) : normalizedHS A ≤ ‖A‖ := by
  have h₁ : normalizedHS A ^ 2 ≤ ‖A‖^2 := by
    rw [normalizedHS_sq, sq, ← l2_opNorm_conjTranspose_mul_self]
    exact (Complex.re_le_norm _).trans (norm_normalized_trace _)
  nlinarith [norm_nonneg A]

namespace Gap

open Cut

variable {S X : Tensor ι d} {ρ L C : ℝ} {G : Gate ι d}

lemma initial_mass (hc : 0 ≤ C) (h : ∀ i, ‖block X i‖ ≤ C) :
    Real.sqrt (mass X) ≤ d * (C * Real.sqrt (Fintype.card ι)) := by
  refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
  rw [mul_pow]
  apply mass_le
  intro i
  have he := (normalizedHS_op_le _).trans (h i)
  exact pow_le_pow_left₀ (hn_nonneg _) ((div_le_iff₀ (by positivity)).mp he) 2

lemma hn_contract (q : Matrix (Fin d) (Fin d) ℂ) (X : Tensor ι d) :
    hn (contract q X) ≤ (d:ℝ)^2 * ‖q‖ * Real.sqrt (mass X) := by
  have he (i j : Fin d) : hn (q i j • X j i) ≤ ‖q‖ * Real.sqrt (mass X) := by
    rw [hn_smul]
    exact mul_le_mul (norm_coefficient q i j) (entry_le X (j,i)) (hn_nonneg _) (norm_nonneg _)
  unfold contract
  refine ((hn_sum_le _ _).trans (sum_le_sum fun i _ =>
    (hn_sum_le _ _).trans (sum_le_sum fun j _ => he i j))).trans ?_
  rw [sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma channel_contract (G : Gate ι d) (q : Matrix (Fin d) (Fin d) ℂ) (X : Tensor ι d) :
    averageChannel G (contract q X) = contract q (channelTensor G X) := by
  change channelLinear G (contract q X) = _
  simp only [contract, map_sum, map_smul]
  rfl

lemma iterate_contract (G : Gate ι d) (q : Matrix (Fin d) (Fin d) ℂ)
    (X : Tensor ι d) (l : ℕ) :
    (averageChannel G)^[l] (contract q X) = contract q ((channelTensor G)^[l] X) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, channel_contract]

theorem Quadratic.charge (h : Quadratic (gateTensor G) S ρ L) (hx : Covariant S X)
    (hc : 0 ≤ C) (hs : ∀ i, ‖block X i‖ ≤ C) (q : Matrix (Fin d) (Fin d) ℂ) (l : ℕ) :
    normalizedHS ((averageChannel G)^[l] (contract q X)) ≤
      (d:ℝ)^3 * C * ‖q‖ * Real.exp (-(l:ℝ) / (2 * denominator L)) := by
  rw [iterate_contract, normalizedHS, div_le_iff₀ (by positivity)]
  refine (hn_contract _ _).trans ?_
  have he := (h.decay hx l).trans
    (mul_le_mul_of_nonneg_right (initial_mass hc hs) (Real.exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (d:ℝ)^2 * ‖q‖)).trans ?_
  exact le_of_eq (by ring)

end Gap

end Kpz.Profile.Scatter
