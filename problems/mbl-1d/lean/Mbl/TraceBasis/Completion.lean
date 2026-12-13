module

public import Mbl.Memory.Spectrum
public import Mathlib.Analysis.Matrix.Order

/-!
# Completing orthogonal columns to a unitary basis

A matrix with diagonal Gram matrix has orthogonal columns. Normalize
the nonzero columns and complete them to a basis in the original
indexing. This includes the singular case needed for rounding a
positive operator valued measure.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory
open scoped ComplexOrder

variable {K : Type*} [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
lemma column_inner (Y : Matrix K K ℂ) (i j : K) :
    inner ℂ (WithLp.toLp 2 (Y.col i) : EuclideanSpace ℂ K)
      (WithLp.toLp 2 (Y.col j)) = (star Y * Y) i j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp [dotProduct, Matrix.mul_apply, star_eq_conjTranspose]

/-- A matrix whose Gram matrix is diagonal is a unitary times the
nonnegative square root of the diagonal. -/
theorem complete_columns (Y : Matrix K K ℂ) (d : K → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hy : star Y * Y = realDiag d) :
    ∃ W ∈ unitary (Matrix K K ℂ), Y = W * realDiag (Real.sqrt ∘ d) := by
  let v (i : K) : EuclideanSpace ℂ K := WithLp.toLp 2 (Y.col i)
  let w (i : K) := (Real.sqrt (d i) : ℂ)⁻¹ • v i
  let S := {i | 0 < d i}
  have hv (i j : K) : inner ℂ (v i) (v j) = realDiag d i j :=
    (column_inner Y i j).trans (congrArg (fun A : Matrix K K ℂ => A i j) hy)
  have horth : Orthonormal ℂ (S.domRestrict w) := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℂ (w i.val) (w j.val) = _
    simp only [w, inner_smul_left, inner_smul_right, hv, map_inv₀,
      Complex.conj_ofReal, realDiag]
    by_cases he : i = j
    · subst j
      have hi : 0 < d i.val := i.prop
      rw [ite_eq_left rfl, diagonal_apply_eq, ← mul_assoc, ← mul_inv,
        ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hi.le, inv_mul_cancel₀]
      exact Complex.ofReal_ne_zero.mpr hi.ne'
    · rw [ite_eq_right he, diagonal_apply_ne _ (fun hh => he (Subtype.ext hh)), mul_zero, mul_zero]
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    finrank_euclideanSpace
  let W := (EuclideanSpace.basisFun K ℂ).toBasis.toMatrix b.toBasis
  have hw : W ∈ unitary (Matrix K K ℂ) :=
    (EuclideanSpace.basisFun K ℂ).toMatrix_orthonormalBasis_mem_unitary b
  refine ⟨W, hw, ?_⟩
  ext i j
  rw [realDiag, Matrix.mul_diagonal]
  change Y i j = b j i * (Real.sqrt (d j) : ℂ)
  rcases (hd j).eq_or_lt with hj | hj
  · have hn : v j = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℂ)).mp
      rw [hv, realDiag, diagonal_apply_eq, ← hj, Complex.ofReal_zero]
    have he : Y i j = 0 := congrArg (fun z : EuclideanSpace ℂ K => z i) hn
    simp [he, ← hj]
  · have hn := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hj).ne'
    rw [hb j hj]
    change Y i j = ((Real.sqrt (d j) : ℂ)⁻¹ * Y i j) * _
    rw [mul_comm _ (Y i j), mul_assoc, inv_mul_cancel₀ hn, mul_one]

end Mbl.TraceBasis
