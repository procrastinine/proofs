module

public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Joint orthonormal eigenvectors of a family of complex matrices

The parameter set need not be finite. Split each matrix into two Hermitian
parts, apply the decomposition into joint eigenspaces, and choose an
orthonormal basis inside each nonzero summand.
-/

@[expose] public section
noncomputable section

open Matrix Complex
namespace Quench.Potts

variable {ι N : Type*} [Fintype N] [DecidableEq N]

/-- Simultaneous diagonalization for a family of Hermitian matrices. -/
theorem hermitian_basis (M : ι → Matrix N N ℂ)
    (h : ∀ i, (M i)ᴴ = M i) (hc : ∀ i j, Commute (M i) (M j)) :
    ∃ b : OrthonormalBasis N ℂ (EuclideanSpace ℂ N), ∀ k i, ∃ z : ℂ,
      M i *ᵥ (b k).ofLp = z • (b k).ofLp := by
  classical
  let A : ι → Module.End ℂ (EuclideanSpace ℂ N) := fun i => (M i).toEuclideanLin
  have ha : ∀ i, (A i).IsSymmetric := by
    intro i
    rw [LinearMap.isSymmetric_iff_isSelfAdjoint, IsSelfAdjoint, LinearMap.star_eq_adjoint]
    unfold A
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, h]
  have hab : Pairwise (Function.onFun Commute A) := by
    intro i j _
    change (toLpLin 2 2 (M i)).comp (toLpLin 2 2 (M j)) =
      (toLpLin 2 2 (M j)).comp (toLpLin 2 2 (M i))
    rw [← Matrix.toLpLin_mul, ← Matrix.toLpLin_mul, (hc i j).eq]
  let V (χ : ι → ℂ) := ⨅ i, (A i).eigenspace (χ i)
  have hd : DirectSum.IsInternal V :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute ha hab
  have ho := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces ha
  let f (χ : ι → ℂ) := (stdOrthonormalBasis ℂ (V χ)).toBasis
  let B := hd.collectedBasis f
  let := FiniteDimensional.fintypeBasisIndex B
  have hon : Orthonormal ℂ B := by
    apply hd.collectedBasis_orthonormal ho
    intro χ
    simp [f]
  let e := Fintype.equivOfCardEq ((Module.finrank_eq_card_basis B).symm.trans
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := N)))
  refine ⟨(B.toOrthonormalBasis hon).reindex e, ?_⟩
  intro k i
  have hm := hd.collectedBasis_mem f (e.symm k)
  have hi := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hm i)
  refine ⟨(e.symm k).1 i, ?_⟩
  simp only [OrthonormalBasis.coe_reindex, Function.comp_apply,
    Module.Basis.coe_toOrthonormalBasis]
  exact congrArg (WithLp.ofLp (p := 2)) hi

/-- Sum with the adjoint and the imaginary multiple of the difference. -/
def part (M : Matrix N N ℂ) : Bool → Matrix N N ℂ
  | false => M + Mᴴ
  | true => I • (M - Mᴴ)

omit [Fintype N] [DecidableEq N] in
theorem part_hermitian (M : Matrix N N ℂ) (k : Bool) : (part M k)ᴴ = part M k := by
  cases k
  · rw [part, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  · rw [part, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I,
      neg_smul, ← smul_neg, neg_sub]

theorem part_commute (X Y : Matrix N N ℂ) (h : Commute X Y) (ha : Commute Xᴴ Y)
    (hb : Commute X Yᴴ) (i j : Bool) : Commute (part X i) (part Y j) := by
  have hs : Commute Xᴴ Yᴴ := by
    simpa only [commute_iff_eq, Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h.eq.symm
  cases i <;> cases j
  · exact (h.add_right hb).add_left (ha.add_right hs)
  · exact ((h.sub_right hb).add_left (ha.sub_right hs)).smul_right _
  · exact ((h.add_right hb).sub_left (ha.add_right hs)).smul_left _
  · exact (((h.sub_right hb).sub_left (ha.sub_right hs)).smul_left _).smul_right _

omit [Fintype N] [DecidableEq N] in
theorem recover (M : Matrix N N ℂ) :
    M = (1/2 : ℂ) • (part M false - I • part M true) := by
  rw [part, part, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add, add_add_sub_cancel,
    ← two_smul ℂ, smul_smul]
  norm_num

theorem joint_basis (M : ι → Matrix N N ℂ) (hc : ∀ i j, Commute (M i) (M j))
    (ha : ∀ i j, Commute (M i)ᴴ (M j)) :
    ∃ b : OrthonormalBasis N ℂ (EuclideanSpace ℂ N), ∀ k i, ∃ z : ℂ,
      M i *ᵥ (b k).ofLp = z • (b k).ofLp := by
  obtain ⟨b, hb⟩ := hermitian_basis (fun p : ι × Bool => part (M p.1) p.2)
    (fun p => part_hermitian _ _) (fun p q => part_commute _ _ (hc _ _) (ha _ _)
      (ha _ _).symm _ _)
  refine ⟨b, fun k i => ?_⟩
  obtain ⟨z, hz⟩ := hb k (i, false)
  obtain ⟨w, hw⟩ := hb k (i, true)
  rw [recover (M i), Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    hz, hw, smul_smul, ← sub_smul, smul_smul]
  exact ⟨_, rfl⟩

end Quench.Potts
end
