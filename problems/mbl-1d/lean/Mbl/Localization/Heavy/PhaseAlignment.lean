module

public import Mbl.Localization.Heavy.NearSpectra
public import Mbl.Probability.Packet
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Aligning the phases of two eigenbases

Choosing each column phase from its diagonal overlap produces a
diagonal unitary at operator distance at most twice the norm of the
off-diagonal part. This covers zero diagonal entries as well.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Heavy

open Matrix Finset Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexConjugate Topology


open Mbl.Probability.Packet

/-- Unit complex phase, chosen to be one at zero. -/
def direction (z : ℂ) := Complex.exp (z.arg * Complex.I)

lemma direction_norm (z : ℂ) : ‖direction z‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma direction_dist (z : ℂ) : ‖z - direction z‖ = |‖z‖ - 1| := by
  have he : z - direction z = ((‖z‖ - 1 : ℝ):ℂ) * direction z := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul, direction,
      Complex.norm_mul_exp_arg_mul_I]
  rw [he, norm_mul, direction_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]

variable {I : Type*} [Fintype I] [DecidableEq I] {W : Matrix I I ℂ}

/-- Column phases read off from the diagonal of a change-of-basis matrix. -/
def phasesOf (W : Matrix I I ℂ) := diagonal (fun i => direction (W i i))

theorem phases_unitary (W : Matrix I I ℂ) : phasesOf W ∈ unitary (Matrix I I ℂ) := by
  apply mem_unitaryGroup_iff.mpr
  rw [phasesOf, star_diag, diagonal_mul_diagonal]
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, direction_norm]

lemma diagonal_size (W : Matrix I I ℂ) (i : I) :
    size (diagonal (diag W) i) = ‖W i i‖ := by
  rw [← sq_eq_sq₀ (size_nonneg _) (norm_nonneg _), size_sq,
    sum_eq_single_of_mem i (mem_univ _)]
  · simp
  · exact fun j _ h => by simp [Ne.symm h]

theorem phases_distance (hw : W ∈ unitary (Matrix I I ℂ)) :
    ‖diagonal (diag W) - phasesOf W‖ ≤ ‖W - diagonal (diag W)‖ := by
  rw [phasesOf, diagonal_sub, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  have hrow : size (W i) = 1 := by
    rw [← sq_eq_sq₀ (size_nonneg _) zero_le_one, size_sq, row_unit hw, one_pow]
  change ‖W i i - direction (W i i)‖ ≤ _
  rw [direction_dist, abs_sub_comm, ← diagonal_size W i, ← hrow]
  have hs : |size (W i) - size (diagonal (diag W) i)| ≤ size ((W-diagonal (diag W)) i) := by
    change |size (W i) - size (diagonal (diag W) i)| ≤ size (W i - diagonal (diag W) i)
    rw [size, size, size, WithLp.toLp_sub]
    exact abs_norm_sub_norm_le _ _
  refine hs.trans (le_of_sq_le_sq ?_ (norm_nonneg _))
  rw [size_sq]
  exact row_square _ i

theorem alignment (hw : W ∈ unitary (Matrix I I ℂ)) :
    ‖W - phasesOf W‖ ≤ 2 * ‖W - diagonal (diag W)‖ := by
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add le_rfl
    (phases_distance hw))

lemma phases_commute (W : Matrix I I ℂ) (E : I → ℝ) :
    Commute (phasesOf W) (realDiag E) := by
  rw [Commute, SemiconjBy, phasesOf, realDiag, diagonal_mul_diagonal,
    diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun _ => mul_comm _ _)

end Mbl.Localization.Heavy
