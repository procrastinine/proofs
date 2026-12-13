import Gacs.MarginalMatrix
import Gacs.CorrelationSupport

/-!
# Spectral coordinates from a positive matrix

Diagonalize the state and its two partial traces. The coefficient matrix
in the new bases is a purification with the three required Gram identities,
also for rank-deficient inputs.
-/

noncomputable section
namespace Gacs.Correlation
open Matrix Finset Real
open scoped ComplexConjugate Kronecker ComplexOrder

variable {I J E : Type*} [Fintype I] [Fintype J] [Fintype E]
  [DecidableEq I] [DecidableEq J] [DecidableEq E]

def eigenRows {M : Matrix I I ℂ} (h : M.IsHermitian) :=
  (h.eigenvectorUnitary : Matrix I I ℂ)ᴴ

theorem eigenRows.unit {M : Matrix I I ℂ} (h : M.IsHermitian) :
    (eigenRows h)ᴴ * eigenRows h = 1 := by
  rw [eigenRows,conjTranspose_conjTranspose]
  exact Unitary.coe_mul_star_self _

theorem eigenRows.diag {M : Matrix I I ℂ} (h : M.IsHermitian) :
    eigenRows h * M * (eigenRows h)ᴴ =
      diagonal (fun i => (h.eigenvalues i : ℂ)) := by
  rw [eigenRows,conjTranspose_conjTranspose]
  have he := h.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at he
  exact he

def diagRoot (p : I → ℝ) := Matrix.diagonal (fun i => (√(p i) : ℂ))

omit [Fintype I] in
theorem diagRoot.adjoint (p : I → ℝ) : (diagRoot p)ᴴ = diagRoot p :=
  diag_self (fun i => √(p i))

theorem diagRoot.square {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) :
    diagRoot p * diagRoot p = Matrix.diagonal (fun i => (p i : ℂ)) := by
  rw [diagRoot,diagonal_mul_diagonal]
  simp only [← Complex.ofReal_mul,mul_self_sqrt (hp _)]

theorem purify {M : Matrix I I ℂ} (h : M.PosSemidef) :
    ∃ A : Matrix I I ℂ, A * Aᴴ = M ∧ Aᴴ * A =
      diagonal (fun i => (h.isHermitian.eigenvalues i : ℂ)) := by
  let U := (h.isHermitian.eigenvectorUnitary : Matrix I I ℂ)
  let D := diagRoot h.isHermitian.eigenvalues
  refine ⟨U*D,?_,?_⟩
  · rw [conjTranspose_mul,show Dᴴ = D from diagRoot.adjoint _,
      ← Matrix.mul_assoc,Matrix.mul_assoc U D D,show D*D = _ from diagRoot.square h.eigenvalues_nonneg]
    have he := h.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at he
    exact he.symm
  · rw [conjTranspose_mul,show Dᴴ = D from diagRoot.adjoint _,Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ U D,show Uᴴ*U = 1 from Unitary.coe_star_mul_self _,Matrix.one_mul]
    exact diagRoot.square h.eigenvalues_nonneg

theorem spectral_total {M : Matrix I I ℂ} (h : M.IsHermitian) (ht : M.trace = 1) :
    ∑ i, h.eigenvalues i = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one,← ht]
  exact h.trace_eq_sum_eigenvalues.symm

theorem local_unit (U : Matrix I I ℂ) (V : Matrix J J ℂ)
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
  rw [conjTranspose_kronecker,← mul_kronecker_mul,hu,hv,one_kronecker_one]

omit [Fintype I] [DecidableEq J] [DecidableEq E] in
theorem rows_of_diag {A : Matrix (I × J) E ℂ} {a : I → ℝ}
    (h : fstState (A * Aᴴ) = diagonal (fun i => (a i : ℂ))) : HasWeights (rows A) a := by
  intro i k
  have he := congrFun (congrFun h i) k
  simp only [fstState,Matrix.of_apply,Matrix.mul_apply,conjTranspose_apply,
    Complex.star_def,diagonal_apply] at he
  rw [Fintype.sum_prod_type]
  exact he

omit [Fintype J] [DecidableEq I] [DecidableEq E] in
theorem cols_of_diag {A : Matrix (I × J) E ℂ} {b : J → ℝ}
    (h : sndState (A * Aᴴ) = diagonal (fun j => (b j : ℂ))) : HasWeights (cols A) b := by
  intro j l
  have he := congrArg (conj : ℂ → ℂ) (congrFun (congrFun h j) l)
  simp only [sndState,Matrix.of_apply,Matrix.mul_apply,conjTranspose_apply,
    Complex.star_def,diagonal_apply,map_sum,map_mul,apply_ite,Complex.conj_ofReal,map_zero] at he
  rw [Fintype.sum_prod_type]
  split_ifs at he ⊢ <;> exact he

omit [Fintype E] [DecidableEq I] [DecidableEq J] in
theorem joint_of_diag {A : Matrix (I × J) E ℂ} {p : E → ℝ}
    (h : Aᴴ * A = diagonal (fun e => (p e : ℂ))) : HasWeights (component A) p := by
  intro e f
  have he := congrArg (conj : ℂ → ℂ) (congrFun (congrFun h e) f)
  simp only [Matrix.mul_apply,conjTranspose_apply,Complex.star_def,diagonal_apply,map_sum,
    map_mul,apply_ite,Complex.conj_ofReal,map_zero,starRingEnd_self_apply] at he
  split_ifs at he ⊢ <;> exact he

end Gacs.Correlation
