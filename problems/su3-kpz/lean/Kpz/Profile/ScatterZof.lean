import Kpz.Profile.ScatterAuxiliary
import Kpz.Profile.ScatterFlatten

/-!
# The Lax operator of a rectangular module

The matrix of transposed generators is the unnormalized invariant
interaction plus the scalar part fixed by the central character.
Subtracting the midpoint of its two roots gives the centered operator
in the Lax family convention.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n d a s : ℕ} [NeZero d]
  (R : RectangleModule ι d a s) (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S) (ha : a ≤ d)

lemma physical_decomposition (i j : Fin d) :
    R.X i j = (∑ b, (2 * S.V.T b i j) • (R.aux S hS ha).T b) +
      ((a : ℂ) * s / d) • (1 : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)) i j := by
  rw [← R.action_unit, R.action_decomposition S hS ha]
  simp only [trace_mul_comm _ (Matrix.single j i _), Matrix.trace_single_mul,
    one_smul, R.aux_T]
  by_cases h : i = j
  · subst j
    rw [trace_single_eq_same, Matrix.one_apply_eq]
    congr 2
    ring
  rw [trace_single_eq_of_ne _ _ _ (Ne.symm h), Matrix.one_apply_ne h, zero_div,
    zero_mul, zero_smul, smul_zero]

lemma flatten_X :
    flatten R.X = (2 : ℂ) • ∑ b, (R.aux S hS ha).T b ⊗ₖ S.V.T b +
      ((a : ℂ) * s / d) • 1 := by
  rw [← map_one flatten]
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [flatten_apply, R.physical_decomposition S hS ha i j,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, kronecker_apply, smul_eq_mul,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

lemma zof :
    Zof (R.aux S hS ha) 2 ((a : ℝ) * s / d - (s - (a : ℝ)) / 2) = flatten R.centered := by
  rw [Zof, centered, map_sub, map_smul, map_one, R.flatten_X S hS ha]
  push_cast
  rw [sub_smul, add_sub_assoc]

lemma zof_square :
    let Z := Zof (R.aux S hS ha) 2 ((a : ℝ) * s / d - (s - (a : ℝ)) / 2)
    Z * Z = (((halfWidth a s) ^ 2 : ℝ) : ℂ) • (1 : Matrix (ι × Fin d) (ι × Fin d) ℂ) := by
  dsimp only
  rw [R.zof, ← map_mul, (R.centered_quadratic ha).square, map_smul, map_one,
    Complex.ofReal_pow]

lemma rof (u : ℝ) :
    Rof (R.aux S hS ha) 2 ((a : ℝ) * s / d - (s - (a : ℝ)) / 2) (halfWidth a s ^ 2) u =
      ((Real.sqrt (u ^ 2 + halfWidth a s ^ 2))⁻¹ : ℂ) •
        flatten (spectralFactor R.centered u 0) := by
  rw [Rof, R.zof, spectralFactor, zero_add, map_add, map_smul, map_smul, map_one]

end Kpz.Profile.Scatter.RectangleModule
