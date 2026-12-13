import Kpz.Profile.ScatterGapEnergy
import Kpz.Profile.ScatterGapCovariance

/-!
# Exponential decay on the adjoint space

The quadratic commutator bound turns the loss of the averaged
channel into an inverse-square estimate on its invariant subspace
of adjoint tensors.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily Kpz.Rows Kpz.Rows.Gate
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter.Gap

open Cut

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {S X : Tensor ι d} {ρ L : ℝ} {G : Gate ι d}

def denominator (L : ℝ) : ℝ := 1256 * L^2

lemma denominator_pos (h : 1 ≤ L) : 0 < denominator L := by
  have hL := zero_lt_one.trans_le h
  unfold denominator
  positivity

lemma Quadratic.decay_step (h : Quadratic (gateTensor G) S ρ L) (hx : Covariant S X) :
    mass (channelTensor G X) ≤ Real.exp (-1 / denominator L) * mass X := by
  have hp := denominator_pos h.size
  have hg : mass X ≤ denominator L * (mass X - mass (channelTensor G X)) := h.gap hx
  have h₁ := (div_le_iff₀ hp).mpr (hg.trans (le_of_eq (mul_comm _ _)))
  have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-1 / denominator L)) (mass_nonneg X)
  refine le_trans ?_ h₂
  rw [add_mul, one_mul, div_mul_eq_mul_div, neg_one_mul, neg_div]
  linarith only [h₁]

lemma Quadratic.decay_power (h : Quadratic (gateTensor G) S ρ L) (hx : Covariant S X) (l : ℕ) :
    Covariant S ((channelTensor G)^[l] X) ∧
      mass ((channelTensor G)^[l] X) ≤ Real.exp (-(l:ℝ) / denominator L) * mass X := by
  induction l with
  | zero => simpa using hx
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.1.channel G h.action, (h.decay_step ih.1).trans ?_⟩
    refine (mul_le_mul_of_nonneg_left ih.2 (Real.exp_pos _).le).trans ?_
    rw [← mul_assoc, ← Real.exp_add, Nat.cast_succ, ← add_div,
      show (-1:ℝ) + -(l:ℝ) = -(l + 1:ℝ) by ring]

theorem Quadratic.decay (h : Quadratic (gateTensor G) S ρ L) (hx : Covariant S X) (l : ℕ) :
    Real.sqrt (mass ((channelTensor G)^[l] X)) ≤
      Real.sqrt (mass X) * Real.exp (-(l:ℝ) / (2 * denominator L)) := by
  refine (Real.sqrt_le_iff).mpr ⟨by positivity, (h.decay_power hx l).2.trans ?_⟩
  rw [mul_pow, Real.sq_sqrt (mass_nonneg _), sq, ← Real.exp_add,
    show -(l:ℝ) / (2 * denominator L) + -(l:ℝ) / (2 * denominator L) =
      -(l:ℝ) / denominator L by ring, mul_comm]

end Kpz.Profile.Scatter.Gap
