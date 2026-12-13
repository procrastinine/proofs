module

public import Mbl.Jacobi.Jets
public import Mbl.Localization.Modes

/-!
# A real tridiagonal matrix and its orthonormal eigenvectors

The spectral theorem applied to the physical matrix gives the data used
in the recurrence argument. Indices in the finite-dimensional vector space
start at zero, while positions on the path run from one to n.
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped InnerProductSpace

namespace Mbl.Jacobi

variable {n : ℕ}

/-- Position on the path of a finite-dimensional coordinate. -/
def site (i : Fin n) := i.val + 1

lemma site_mem (i : Fin n) : 1 ≤ site i ∧ site i ≤ n := ⟨Nat.succ_pos _, i.isLt⟩

lemma site_injective : Function.Injective (site (n := n)) := by
  intro i j h
  exact Fin.ext (Nat.succ.inj h)

lemma exists_site {i : ℕ} (hi : 1 ≤ i) (hn : i ≤ n) : ∃ a : Fin n, site a = i :=
  ⟨⟨i - 1, by omega⟩, Nat.sub_add_cancel hi⟩

/-- Embed a column by giving it zero entries outside the path. -/
def extend (x : Fin n → ℝ) (k : ℕ) := ∑ i, if site i = k then x i else 0

@[simp] lemma extend_site (x : Fin n → ℝ) (i : Fin n) : extend x (site i) = x i := by
  simp [extend, site_injective.eq_iff]

lemma extend_outside (x : Fin n → ℝ) (k : ℕ) (h : k = 0 ∨ n < k) : extend x k = 0 := by
  have he (i : Fin n) : site i ≠ k := by have := site_mem i; omega
  simp [extend, he]

namespace Chain

variable (A : Chain n)

/-- The upper and lower off-diagonals are transposes of one another. -/
def edgeMatrix : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if site j = i.val then A.t i.val else 0

/-- The real Jacobi matrix. -/
def matrix : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun i => A.v (site i)) + A.edgeMatrix + A.edgeMatrixᵀ

theorem hermitian : A.matrix.IsHermitian := by
  ext i j
  rw [conjTranspose_apply, star_trivial]
  change (diagonal fun k => A.v (site k)) j i + A.edgeMatrix j i + A.edgeMatrix i j =
    (diagonal fun k => A.v (site k)) i j + A.edgeMatrix i j + A.edgeMatrix j i
  have hd : (diagonal fun k => A.v (site k)) j i = (diagonal fun k => A.v (site k)) i j := by
    by_cases h : i = j <;> simp [h, Ne.symm]
  rw [hd]
  ring

private lemma upper (i j : Fin n) :
    A.edgeMatrix j i = if site j = site i + 1 then A.t (site i) else 0 := by
  simp only [edgeMatrix, Matrix.of_apply, site, Nat.add_right_cancel_iff]
  by_cases h : i.val + 1 = j.val
  · simp [h]
  · simp [h, Ne.symm h]

lemma matrix_mulVec (x : Fin n → ℝ) (i : Fin n) :
    (A.matrix *ᵥ x) i = A.v (site i) * x i + A.t i.val * extend x i.val +
      A.t (site i) * extend x (site i + 1) := by
  rw [matrix, add_mulVec, add_mulVec, Pi.add_apply, Pi.add_apply, mulVec_diagonal]
  congr 1
  · congr 1
    simp only [mulVec, dotProduct, edgeMatrix, Matrix.of_apply, extend, mul_sum,
      ite_mul, mul_ite, mul_zero, zero_mul]
  · simp only [mulVec, dotProduct, transpose_apply, A.upper, extend, mul_sum,
      ite_mul, mul_ite, mul_zero, zero_mul]

/-- An orthonormal eigenbasis furnished by the spectral theorem. -/
def basis := A.hermitian.eigenvectorBasis

lemma basis_complete (i j : Fin n) :
    ∑ a, (A.basis a).ofLp i * (A.basis a).ofLp j = if i = j then 1 else 0 := by
  exact (Localization.spectral A.hermitian).complete i j

/-- Complete orthonormal data satisfying all recurrence equations, with
no simplicity requirement. -/
def modes : Modes A where
  e := A.hermitian.eigenvalues
  u a := extend (A.basis a).ofLp
  outside a := extend_outside _
  orthogonal a b := by
    change ∑ i : Fin n, extend (A.basis a).ofLp (site i) * extend (A.basis b).ofLp (site i) = _
    simp only [extend_site]
    exact (Localization.spectral A.hermitian).orthogonal a b
  complete i j hi hn := by
    obtain ⟨r, rfl⟩ := exists_site hi hn
    by_cases hj : j = 0 ∨ n < j
    · have he : site r ≠ j := by omega
      simp [extend_outside _ j hj, he]
    obtain ⟨s, rfl⟩ := exists_site (n := n) (i := j) (by omega) (by omega)
    simpa only [extend_site, site_injective.eq_iff] using A.basis_complete r s
  eigen a i hi hn := by
    obtain ⟨r, rfl⟩ := exists_site hi hn
    have h := congrFun (A.hermitian.mulVec_eigenvectorBasis a).symm r
    rw [A.matrix_mulVec, Pi.smul_apply, smul_eq_mul] at h
    rw [extend_site, show site r - 1 = r.val from Nat.add_sub_cancel _ _]
    exact h

end Chain

end Mbl.Jacobi
