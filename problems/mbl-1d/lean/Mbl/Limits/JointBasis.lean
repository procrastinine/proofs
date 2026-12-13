module

public import Mbl.Memory.Sign
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-!
# A common eigenbasis for conserved observables

A family of pairwise commuting Hermitian matrices admits a simultaneous
unitary diagonalization. The family may have an arbitrary index type,
since a finite collection of joint eigenspaces already spans the
finite-dimensional state space.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open Matrix Mbl.Memory Finset
open scoped Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

open scoped Function

omit [DecidableEq ι] in
/-- A basis subordinate to an orthogonal decomposition, including families
with infinitely many zero summands. -/
lemma subordinate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (hn : Module.finrank ℂ E = Fintype.card ι)
    (V : κ → Submodule ℂ E)
    (ho : OrthogonalFamily ℂ (fun x => V x) fun x => (V x).subtypeₗᵢ)
    (hv : iSup V = ⊤) :
    ∃ b : OrthonormalBasis ι ℂ E, ∃ χ : ι → κ, ∀ j, b j ∈ V (χ j) := by
  classical
  have hf := (Submodule.fg_iff_compact (⊤ : Submodule ℂ E)).mp Module.Finite.fg_top
  obtain ⟨s, hs⟩ := hf.exists_finset_of_le_iSup V hv.ge
  let W (x : s) := V x.val
  have hw : iSup W = ⊤ := top_unique (by rw [iSup_subtype]; exact hs)
  have hw' : OrthogonalFamily ℂ (fun x => W x) fun x => (W x).subtypeₗᵢ :=
    ho.comp (Subtype.val_injective (p := fun x => x ∈ s))
  have hi : DirectSum.IsInternal W := hw'.isInternal_iff.mpr (by
    rw [hw, Submodule.top_orthogonal_eq_bot])
  let b := hi.subordinateOrthonormalBasis hn hw'
  let e := (Fintype.equivFin ι).symm
  refine ⟨b.reindex e,
    fun j => (hi.subordinateOrthonormalBasisIndex hn (e.symm j) hw').val,
    fun j => ?_⟩
  rw [OrthonormalBasis.reindex_apply]
  exact hi.subordinateOrthonormalBasis_subordinate hn (e.symm j) hw'

/-- An orthonormal basis of common eigenvectors, in the index type of the
original matrices. -/
theorem joint_vectors (A : κ → Matrix ι ι ℂ)
    (ha : ∀ i, (A i).IsHermitian) (hc : Pairwise (Commute on A)) :
    ∃ b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι), ∃ χ : ι → κ → ℂ,
      ∀ j i, toEuclideanLin (A i) (b j) = χ j i • b j := by
  classical
  let T (i : κ) : Module.End ℂ (EuclideanSpace ℂ ι) := toEuclideanLin (A i)
  have ht (i : κ) : (T i).IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr (ha i)
  have htc : Pairwise (Commute on T) := fun _ _ hij =>
    (hc hij).map (Matrix.toLpLinAlgEquiv 2)
  let V (χ : κ → ℂ) := ⨅ i, Module.End.eigenspace (T i) (χ i)
  have hv : ⨆ χ, V χ = ⊤ :=
    LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute ht htc
  obtain ⟨b, χ, hj⟩ := subordinate finrank_euclideanSpace V
    (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces ht) hv
  exact ⟨b, χ, fun j i => Module.End.mem_eigenspace_iff.mp (((Submodule.mem_iInf (fun i => Module.End.eigenspace (T i) (χ j i))).mp (hj j)) i)⟩

/-- Simultaneous diagonalization of a commuting family. -/
theorem joint_basis (A : κ → Matrix ι ι ℂ)
    (ha : ∀ i, (A i).IsHermitian) (hc : Pairwise (Commute on A)) :
    ∃ U ∈ unitary (Matrix ι ι ℂ), ∃ e : κ → ι → ℝ,
      ∀ i, coords U (A i) = realDiag (e i) := by
  obtain ⟨b, χ, hv⟩ := joint_vectors A ha hc
  let U := (EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b.toBasis
  have hu : U ∈ unitary (Matrix ι ι ℂ) :=
    (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b
  refine ⟨U, hu, fun i j => (χ j i).re, fun i => ?_⟩
  have he : A i * U = U * diagonal (fun j => χ j i) := by
    ext k j
    rw [Matrix.mul_diagonal, mul_comm]
    exact congrArg (fun x : EuclideanSpace ℂ ι => x k) (hv j i)
  have hd : coords U (A i) = diagonal (fun j => χ j i) := by
    rw [coords, Matrix.mul_assoc, he, ← Matrix.mul_assoc, (Unitary.mem_iff.mp hu).1, one_mul]
  have hh := coords_hermitian U (ha i)
  rw [hd] at hh ⊢
  congr 1
  funext j
  have h := hh.apply j j
  rw [diagonal_apply_eq, Complex.star_def] at h
  exact (Complex.conj_eq_iff_re.mp h).symm

/-- Two commuting Hermitian matrices, with degeneracies allowed. -/
theorem joint_pair {H A : Matrix ι ι ℂ} (hH : H.IsHermitian) (hA : A.IsHermitian)
    (hc : Commute H A) :
    ∃ U ∈ unitary (Matrix ι ι ℂ), ∃ E a : ι → ℝ,
      coords U H = realDiag E ∧ coords U A = realDiag a := by
  let F : Bool → Matrix ι ι ℂ := fun b => if b then H else A
  have hf : ∀ i, (F i).IsHermitian := by rintro (_|_) <;> [exact hA; exact hH]
  have hp : Pairwise (Commute on F) := by
    rintro (_|_) (_|_) h <;> first | exact (h rfl).elim | exact hc | exact hc.symm
  obtain ⟨U, hU, e, he⟩ := joint_basis F hf hp
  exact ⟨U, hU, e true, e false, he true, he false⟩

end Mbl.Limits
