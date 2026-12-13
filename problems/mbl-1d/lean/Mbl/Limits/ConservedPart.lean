module

public import Mbl.Limits.JointBasis
public import Mbl.Memory.Plateau

/-!
# The conserved part in finite trace

For a finite Hamiltonian the orthogonal projection in trace norm
retains whole equal-energy blocks. Pairing with a commuting matrix
therefore gives the same result before and after the projection. This
also bounds every eigenvalue of the projected spin by one, even for
a degenerate Hamiltonian.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open Matrix Mbl.Memory Finset
open scoped Matrix.Norms.L2Operator

namespace Signs

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H A Z U X : Matrix ι ι ℂ}
  {a E : ι → ℝ}

/-- Orthogonal projection in normalized Hilbert-Schmidt norm. -/
def part (hH : H.IsHermitian) (Z : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  invariantPart hH.eigenvectorUnitary hH.eigenvalues Z

lemma part_hermitian (hH : H.IsHermitian) (hz : Z.IsHermitian) :
    (part hH Z).IsHermitian := by
  apply coords_hermitian
  ext i j
  rw [conjTranspose_apply, of_apply, of_apply]
  split
  · next h => rw [ite_eq_left h.symm, (coords_hermitian _ hz).apply]
  · next h => rw [ite_eq_right (Ne.symm h), star_zero]

lemma part_commutes (hH : H.IsHermitian) (Z : Matrix ι ι ℂ) :
    Commute H (part hH Z) :=
  invariantPart_commute hH.eigenvectorUnitary.property (coords_spectral hH) Z

lemma part_sq (hH : H.IsHermitian) (Z : Matrix ι ι ℂ) :
    hsSq (part hH Z) = plateau hH Z :=
  hsSq_invariantPart hH.eigenvectorUnitary.property _ _

/-- Exact testing against any matrix commuting with the Hamiltonian. -/
theorem part_test (hH : H.IsHermitian) (Z : Matrix ι ι ℂ) (hx : Commute H X) :
    trace (part hH Z * X) = trace (Z * X) := by
  have hu := hH.eigenvectorUnitary.property
  rw [← coords_trace hu (part hH Z * X), ← coords_trace hu (Z * X),
    coords_mul hu, coords_mul hu, part]
  simp only [trace, diag_apply, Matrix.mul_apply, coords_invariantPart hu]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · rfl
  · next h => rw [coords_zero_of_commute hu (coords_spectral hH) hx
      (Ne.symm h), mul_zero, mul_zero]

theorem part_trace (hH : H.IsHermitian) (Z : Matrix ι ι ℂ) : trace (part hH Z) = trace Z := by
  simpa only [mul_one] using part_test hH Z (Commute.one_right H)

lemma commute_dressed (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hE : coords U H = realDiag E) (a : ι → ℝ) :
    Commute H (dressed U a) := by
  have he : H = dressed U E := coords_injective hU (hE.trans (coords_dressed hU E).symm)
  rw [he]
  exact dressed_commute hU _ _

lemma test_column (hU : U ∈ unitary (Matrix ι ι ℂ)) (A : Matrix ι ι ℂ) (i : ι) :
    trace (A * dressed U (Pi.single i 1)) = coords U A i i := by
  rw [← coords_trace hU, coords_mul hU, coords_dressed hU]
  simp [trace, realDiag, Matrix.mul_diagonal, Pi.single_apply,
    apply_ite (fun x : ℝ => (x : ℂ)), mul_ite]

/-- In any joint eigenbasis of the Hamiltonian and its conserved part,
the latter's eigenvalues are precisely spin expectations. -/
theorem part_diagonal (hH : H.IsHermitian) (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hE : coords U H = realDiag E) (ha : coords U (part hH Z) = realDiag a) (i : ι) :
    (coords U Z i i).re = a i := by
  have he := part_test hH Z (commute_dressed hU hE (Pi.single i 1))
  rw [test_column hU, test_column hU, ha, realDiag, diagonal_apply_eq] at he
  rw [← he, Complex.ofReal_re]

lemma real_diagonal_bound (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hz : Z ∈ unitary (Matrix ι ι ℂ)) (i : ι) : |(coords U Z i i).re| ≤ 1 := by
  let : Nonempty ι := ⟨i⟩
  exact (Complex.abs_re_le_norm _).trans ((entry_le_opNorm (coords U Z) i i).trans_eq
    (CStarRing.norm_of_mem_unitary (coords_unitary hU hz)))

/-- The conserved part of a unitary has operator norm at most one. -/
theorem part_norm (hH : H.IsHermitian) (hz : Z.IsHermitian) (hzz : Z * Z = 1) :
    ‖part hH Z‖ ≤ 1 := by
  obtain ⟨U, hU, E, a, hE, ha⟩ := joint_pair hH (part_hermitian hH hz) (part_commutes hH Z)
  rw [← coords_norm hU, ha, realDiag, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Complex.norm_real, Real.norm_eq_abs, ← part_diagonal hH hU hE ha]
  exact real_diagonal_bound hU (unitary_of_sign hz hzz) i

lemma part_eigen_bound (hH : H.IsHermitian) (hz : Z.IsHermitian) (hzz : Z * Z = 1)
    (hU : U ∈ unitary (Matrix ι ι ℂ)) (ha : coords U (part hH Z) = realDiag a) (i : ι) :
    |a i| ≤ 1 := by
  have h := part_norm hH hz hzz
  rw [← coords_norm hU, ha, realDiag, Matrix.l2_opNorm_diagonal] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    (pi_norm_le_iff_of_nonneg zero_le_one).mp h i

end Signs

end Mbl.Limits
