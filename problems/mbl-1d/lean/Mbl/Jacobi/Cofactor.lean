module

public import Mbl.Jacobi.Deletion
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# A rank-one comparison and a principal cofactor

If an eigenvector has squared mass at least 1/N at a site, the field
at this site is N-Lipschitz as a function of the energy on the whole
set of such eigenpairs. The two energies being compared need not be on
the same ordered branch. The comparison and the cofactor identity remain
valid at a repeated eigenvalue.
-/

@[expose] public section
noncomputable section

open Matrix Finset Function

namespace Mbl.Jacobi

variable {I : Type*} [Fintype I] [DecidableEq I]

private lemma adjugate_inverse_pair {U V : Matrix I I ℝ} (h : U * V = 1) :
    U.adjugate = U.det • V := by
  calc
    _ = U.adjugate * (U * V) := by rw [h, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

lemma adjugate_similarity {U V : Matrix I I ℝ} (hu : U * V = 1) (hv : V * U = 1)
    (B : Matrix I I ℝ) :
    (U * B * V).adjugate = U * B.adjugate * V := by
  rw [adjugate_mul_distrib, adjugate_mul_distrib, adjugate_inverse_pair hu,
    adjugate_inverse_pair hv, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul,
    ← det_mul, hv, det_one, one_smul, Matrix.mul_assoc]

/-- At an eigenvalue every cofactor is the product of level differences
times the corresponding entry of the rank-one projection. -/
theorem cofactor_eigenvalue_pair {H : Matrix I I ℝ} (hH : H.IsHermitian) (a i j : I) :
    (Matrix.scalar I (hH.eigenvalues a) - H).adjugate i j =
      ((hH.eigenvectorBasis a).ofLp i * (hH.eigenvectorBasis a).ofLp j) *
        ∏ b ∈ univ.erase a, (hH.eigenvalues a - hH.eigenvalues b) := by
  let U : Matrix I I ℝ := hH.eigenvectorUnitary
  have hu : U * star U = 1 := hH.eigenvectorUnitary.property.2
  have hv : star U * U = 1 := hH.eigenvectorUnitary.property.1
  have hdec : H = U * diagonal hH.eigenvalues * star U := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hz : Matrix.scalar I (hH.eigenvalues a) - H =
      U * diagonal (fun b => hH.eigenvalues a - hH.eigenvalues b) * star U := by
    rw [← diagonal_sub (fun _ : I => hH.eigenvalues a) hH.eigenvalues,
      ← smul_one_eq_diagonal, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hu, ← hdec, Matrix.scalar_apply, smul_one_eq_diagonal]
  rw [hz, adjugate_similarity hu hv, adjugate_diagonal, Matrix.mul_apply,
    sum_eq_single_of_mem a (mem_univ a)]
  · rw [mul_diagonal, star_eq_conjTranspose, conjTranspose_apply, star_trivial]
    dsimp only [U]
    simp only [hH.eigenvectorUnitary_apply]
    ring
  · intro b _ hb
    rw [mul_diagonal, prod_eq_zero (mem_erase.mpr ⟨hb.symm, mem_univ _⟩) (sub_self _)]
    simp

/-- In particular a principal cofactor measures the local mass. -/
theorem cofactor_eigenvalue {H : Matrix I I ℝ} (hH : H.IsHermitian) (a i : I) :
    (Matrix.scalar I (hH.eigenvalues a) - H).adjugate i i =
      ((hH.eigenvectorBasis a).ofLp i) ^ 2 *
        ∏ b ∈ univ.erase a, (hH.eigenvalues a - hH.eigenvalues b) := by
  simpa only [sq] using cofactor_eigenvalue_pair hH a i i

omit [DecidableEq I] in
lemma dot_le_one {u v : I → ℝ} (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1) :
    |u ⬝ᵥ v| ≤ 1 := by
  have h := sum_mul_sq_le_sq_mul_sq univ u v
  rw [hu, hv, one_mul] at h
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs, one_pow]
  exact h

omit [DecidableEq I] in
lemma mass_bounds {u : I → ℝ} (hu : ∑ i, u i ^ 2 = 1) :
    ∃ i, 1 ≤ Fintype.card I * u i ^ 2 ∧ u i ^ 2 ≤ 1 := by
  have : Nonempty I := by
    by_contra! h
    simp at hu
  obtain ⟨i, _, hmax⟩ := exists_max_image univ (fun i => u i ^ 2) univ_nonempty
  have h := sum_le_sum (s := univ) hmax
  rw [hu, sum_const, card_univ, nsmul_eq_mul] at h
  exact ⟨i, h, (single_le_sum (fun j _ => sq_nonneg (u j)) (mem_univ i)).trans_eq hu⟩

private lemma weighted_difference {R : Type*} [CommRing R]
    (x : I → R) (i : I) (s t : R) (u v : I → R) :
    (u ⬝ᵥ diagonal (update x i s) *ᵥ v) - (u ⬝ᵥ diagonal (update x i t) *ᵥ v) =
      (s - t) * (u i * v i) := by
  simp only [dotProduct, mulVec_diagonal, ← sum_sub_distrib]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [update_self, update_self]
    ring
  · intro j _ hj
    rw [update_of_ne hj, update_of_ne hj, sub_self]

/-- The comparison uses only symmetry and ring operations, so it also
applies over a ring that records first derivatives. -/
theorem symmetric_difference {R : Type*} [CommRing R]
    {A : Matrix I I R} (hA : A.IsSymm) (x : I → R) (i : I) {s t e f : R} {u v : I → R}
    (hu : (A + diagonal (update x i s)) *ᵥ u = e • u)
    (hv : (A + diagonal (update x i t)) *ᵥ v = f • v) :
    (s - t) * (u i * v i) = (e - f) * (u ⬝ᵥ v) := by
  have he : (u ⬝ᵥ (A + diagonal (update x i s)) *ᵥ v) = e * (u ⬝ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hA.add (isSymm_diagonal _)).eq, hu,
      smul_dotProduct, smul_eq_mul]
  have hf : (u ⬝ᵥ (A + diagonal (update x i t)) *ᵥ v) = f * (u ⬝ᵥ v) := by
    rw [hv, dotProduct_smul, smul_eq_mul]
  rw [← weighted_difference x, sub_mul, ← he, ← hf, add_mulVec, add_mulVec,
    dotProduct_add, dotProduct_add, add_sub_add_left_eq_sub]

/-- Comparing two normalized eigenvectors across a rank-one perturbation
does not require the labels of the levels to agree. -/
theorem rank_one_identity {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (x : I → ℝ) (i : I) {s t e f : ℝ} {u v : I → ℝ}
    (hu : (A + diagonal (update x i s)) *ᵥ u = e • u)
    (hv : (A + diagonal (update x i t)) *ᵥ v = f • v) :
    (s - t) * (u i * v i) = (e - f) * (u ⬝ᵥ v) := by
  exact symmetric_difference hA.isSymm x i hu hv

theorem rank_one_distance {A : Matrix I I ℝ} (hA : A.IsHermitian)
    (x : I → ℝ) (i : I) {s t e f : ℝ} {u v : I → ℝ}
    (hu : (A + diagonal (update x i s)) *ᵥ u = e • u)
    (hv : (A + diagonal (update x i t)) *ᵥ v = f • v)
    (hu' : ∑ j, u j ^ 2 = 1) (hv' : ∑ j, v j ^ 2 = 1)
    (hi : 1 ≤ Fintype.card I * u i ^ 2) (hj : 1 ≤ Fintype.card I * v i ^ 2) :
    |s - t| ≤ Fintype.card I * |e - f| := by
  have hw : 1 ≤ Fintype.card I * |u i * v i| := by
    apply (sq_le_sq₀ zero_le_one (by positivity)).mp
    rw [one_pow, mul_pow, sq_abs, mul_pow]
    have h := mul_le_mul hi hj zero_le_one (by positivity)
    linarith
  have he := congrArg abs (rank_one_identity hA x i hu hv)
  rw [abs_mul (s - t), abs_mul (e - f)] at he
  refine (le_mul_of_one_le_right (abs_nonneg (s - t)) hw).trans ?_
  rw [mul_left_comm, he]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
    (dot_le_one hu' hv')) (Nat.cast_nonneg _)

end Mbl.Jacobi
