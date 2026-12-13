module

public import Mbl.Memory.Spectrum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

/-!
# Operator norm estimates from absolute row sums

A Hermitian matrix with bounded absolute row sums has operator norm at
most the same bound. This comparison is uniform in the matrix size.
-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

section Rows

variable {ι : Type*} [Fintype ι]

/-- A uniform bound on absolute row sums. -/
def Rows (A : Matrix ι ι ℂ) (r : ℝ) : Prop := ∀ i, ∑ j, ‖A i j‖ ≤ r

theorem Rows.mono {A : Matrix ι ι ℂ} {r s : ℝ} (hA : Rows A r) (h : r ≤ s) :
    Rows A s := fun i => (hA i).trans h

variable [DecidableEq ι]

/-- An absolute row bound controls the Euclidean operator norm of a Hermitian matrix. -/
theorem Rows.opNorm {A : Matrix ι ι ℂ} {r : ℝ}
    (h : Rows A r) (hr : 0 ≤ r) (hA : A.IsHermitian) : ‖A‖ ≤ r := by
  rw [← coords_norm hA.eigenvectorUnitary.property A, coords_spectral hA,
    realDiag, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hr).mpr fun i => ?_
  let v := (hA.eigenvectorBasis i).ofLp
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun k => ‖v k‖)
    ⟨i, Finset.mem_univ _⟩
  have hp : 0 < ‖v j‖ := by
    by_contra! hz
    apply hA.eigenvectorBasis.orthonormal.ne_zero i
    exact PiLp.ext fun k => norm_le_zero_iff.mp ((hj k (Finset.mem_univ _)).trans hz)
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = ‖(A *ᵥ v) j‖ := by
      rw [show A *ᵥ v = hA.eigenvalues i • v from hA.mulVec_eigenvectorBasis i,
        Pi.smul_apply, norm_smul, Complex.norm_real]
    _ ≤ ∑ k, ‖A j k * v k‖ := norm_sum_le _ _
    _ ≤ ∑ k, ‖A j k‖ * ‖v j‖ := Finset.sum_le_sum fun k hk => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hj k hk) (norm_nonneg _)
    _ ≤ r * ‖v j‖ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (h j) hp.le

omit [Fintype ι] in
theorem realDiag_hermitian (f : ι → ℝ) : (realDiag f).IsHermitian := by
  change star (realDiag f) = _
  simp [realDiag, star_diag]

end Rows

end Mbl.Memory
