module

public import Mbl.TraceBasis.Assignment

/-!
# Polar rounding inside each label subspace

Compress the transition matrix between two bases separately to each
label. Polar rounding of the square compressions supplies a unitary
which acts within the label subspaces. Its overlap with each column
of the original matrix is at least the mass of that column on the
matching rows.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory
open scoped ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K]
    {X : Matrix K K ℂ}

lemma compression (hx : X ∈ unitary (Matrix K K ℂ)) (p : K → Prop) [DecidablePred p] :
    let Y := X.submatrix ((↑) : Subtype p → K) ((↑) : Subtype p → K)
    Y * star Y ≤ 1 := by
  let S := univ.filter p
  let e := ((↑) : Subtype p → K)
  have ht : ∑ j ∈ S, outer (X.col j) ≤ 1 :=
    (sum_le_univ_sum_of_nonneg (fun j => outer_nonneg (X.col j))).trans_eq
      ((sum_outer X).trans (Unitary.mem_iff.mp hx).2)
  have hm := (Matrix.le_iff.mp ht).submatrix e
  rw [Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply,
    submatrix_one e Subtype.val_injective] at hm
  have he : (∑ j ∈ S, outer (X.col j)).submatrix e e =
      ∑ j, outer ((X.submatrix e e).col j) := by
    rw [Finset.sum_subtype S (p := p) (by simp [S])]
    ext i j
    simp only [submatrix_apply, Matrix.sum_apply]
    rfl
  rw [he, sum_outer] at hm
  exact hm

variable [DecidableEq I] {m : K → I}

/-- A matrix preserving each block of a labeling. -/
def Preserves (m : K → I) (Y : Matrix K K ℂ) : Prop :=
  ∀ j k, m j ≠ m k → Y j k = 0

/-- Place each block back into its original coordinates. -/
def assemble (m : K → I)
    (Y : ∀ i, Matrix {j // m j = i} {j // m j = i} ℂ) : Matrix K K ℂ :=
  Matrix.of fun j k => if h : m j = m k then Y (m k) ⟨j, h⟩ ⟨k, rfl⟩ else 0

section

variable (Y : ∀ i, Matrix {j // m j = i} {j // m j = i} ℂ)

omit [Fintype K] [DecidableEq K] in
lemma assemble_preserves : Preserves m (assemble m Y) := by
  intro j k hj
  simp [assemble, hj]

omit [Fintype K] [DecidableEq K] in
lemma assemble_apply {i : I} {j k : K} (hj : m j = i) (hk : m k = i) :
    assemble m Y j k = Y i ⟨j, hj⟩ ⟨k, hk⟩ := by
  cases hk
  simp [assemble, hj]

omit [DecidableEq K] in
/-- Multiplication by the assembled adjoint on a diagonal block only
uses entries of the other matrix in that same block. -/
lemma assemble_overlap (X : Matrix K K ℂ) {i : I} {j k : K} (hj : m j = i)
    (hk : m k = i) :
    (star (assemble m Y) * X) j k =
      (star (Y i) * X.submatrix ((↑) : {a // m a = i} → K)
        ((↑) : {a // m a = i} → K)) ⟨j, hj⟩ ⟨k, hk⟩ := by
  simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply, submatrix_apply]
  symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro a ha
    have he : m a ≠ m j := fun he => ha ⟨⟨a, he.trans hj⟩, rfl⟩
    rw [assemble_preserves Y _ _ he, star_zero, zero_mul]
  · intro a
    rw [assemble_apply Y a.prop hj]

lemma assemble_unitary (h : ∀ i, Y i ∈ unitary _) :
    assemble m Y ∈ unitary (Matrix K K ℂ) := by
  apply mem_unitaryGroup_iff'.mpr
  ext j k
  by_cases he : m j = m k
  · have ht : (assemble m Y).submatrix
        ((↑) : {a // m a = m k} → K) Subtype.val = Y (m k) := by
      ext a b
      exact assemble_apply Y a.prop b.prop
    rw [assemble_overlap Y _ he rfl, ht, (Unitary.mem_iff.mp (h _)).1]
    simp [Matrix.one_apply, Subtype.ext_iff]
  · rw [Matrix.one_apply_ne (show j ≠ k from fun h => he (congrArg m h)), Matrix.mul_apply]
    refine sum_eq_zero fun a _ => ?_
    rw [star_eq_conjTranspose, conjTranspose_apply]
    by_cases h' : m a = m j
    · rw [assemble_preserves Y _ _ (fun he' => he (h'.symm.trans he')), mul_zero]
    · rw [assemble_preserves Y _ _ h', star_zero, zero_mul]

end

/-- A block unitary matching the transition matrix on every block
in the sense of a simultaneous lower bound on column overlaps. -/
theorem block_polar (hx : X ∈ unitary (Matrix K K ℂ)) (m : K → I) :
    ∃ Y ∈ unitary (Matrix K K ℂ), Preserves m Y ∧
      ∀ j, (∑ k, if m k = m j then Complex.normSq (X k j) else 0) ≤
        ((star Y * X) j j).re := by
  let f (i : I) := X.submatrix ((↑) : {k // m k = i} → K) ((↑) : {k // m k = i} → K)
  have hc (i : I) : f i * star (f i) ≤ 1 := compression hx (fun k => m k = i)
  choose Y hy he using fun i => polar_columns (hc i)
  refine ⟨assemble m Y, assemble_unitary Y hy, assemble_preserves Y, fun j => ?_⟩
  rw [assemble_overlap Y X (j := j) (i := m j) rfl rfl, ← Finset.sum_filter,
    Finset.sum_subtype _ (p := fun k => m k = m j) (by simp)]
  have hl := he (m j) ⟨j, rfl⟩
  rw [Mbl.Localization.column_mass] at hl
  exact hl

end Mbl.TraceBasis
