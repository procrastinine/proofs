module

public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Orthonormal bases adapted to commuting observables

In finite dimension one can discard all zero joint eigenspaces before
choosing a basis of each remaining space. The resulting basis is indexed
by the dimension of the original Hilbert space, with no multiplicity
assumptions on any of the observables.
-/

noncomputable section
namespace Squeezing.Axial

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] {n : ℕ}

/-- Simultaneous real eigenvalues in a common orthonormal basis. -/
theorem joint_basis {ι : Type*} (hn : Module.finrank ℂ V = n)
    (T : ι → V →L[ℂ] V) (hT : ∀ i, (T i).toLinearMap.IsSymmetric)
    (hc : ∀ i j, Commute (T i) (T j)) :
    ∃ (B : OrthonormalBasis (Fin n) ℂ V) (e : ι → Fin n → ℝ),
      ∀ i k, T i (B k) = (e i k : ℂ) • B k := by
  classical
  let A (i : ι) : Module.End ℂ V := (T i).toLinearMap
  have hc' : Pairwise (Function.onFun Commute A) := fun i j _ =>
    congrArg (fun U : V →L[ℂ] V => U.toLinearMap) (hc i j).eq
  let W (χ : ι → ℂ) := ⨅ i, Module.End.eigenspace (A i) (χ i)
  have ho : OrthogonalFamily ℂ (fun χ => W χ) (fun χ => (W χ).subtypeₗᵢ) :=
    LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces (T := A) hT
  let Λ := {χ : ι → ℂ // W χ ≠ ⊥}
  let : Fintype Λ := ho.independent.fintypeNeBotOfFiniteDimensional
  have ho' := ho.comp (Subtype.val_injective (p := fun χ => W χ ≠ ⊥))
  have hsum : (⨆ χ : Λ, W χ.val) = ⊤ := by
    apply top_unique
    rw [← LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hT hc']
    apply iSup_le
    intro χ
    by_cases h : W χ = ⊥
    · exact h.le.trans bot_le
    · exact le_iSup (fun χ : Λ => W χ.val) (⟨χ,h⟩ : Λ)
  have hD : DirectSum.IsInternal (fun χ : Λ => W χ.val) :=
    ho'.isInternal_iff.mpr (by rw [hsum, Submodule.top_orthogonal_eq_bot])
  let B := hD.subordinateOrthonormalBasis hn ho'
  let χ (k : Fin n) := (hD.subordinateOrthonormalBasisIndex hn k ho').val
  refine ⟨B, fun i k => (χ k i).re, ?_⟩
  intro i k
  have h₁ : B k ∈ W (χ k) := hD.subordinateOrthonormalBasis_subordinate hn k ho'
  have h₂ : B k ∈ Module.End.eigenspace (A i) (χ k i) :=
    (Submodule.mem_iInf _).mp h₁ i
  have h₃ : Module.End.HasEigenvector (A i) (χ k i) (B k) :=
    ⟨h₂, by simpa using B.toBasis.ne_zero k⟩
  have h₄ : ((χ k i).re : ℂ) = χ k i := RCLike.conj_eq_iff_re.mp
    ((hT i).conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector h₃))
  rw [h₄]
  exact Module.End.mem_eigenspace_iff.mp h₂

private inductive Axis
  | energy
  | charge
  | intensity

/-- The three commuting observables used by the ladder construction. -/
theorem triple_basis (hn : Module.finrank ℂ V = n) (K Q A : V →L[ℂ] V)
    (hk : K.toLinearMap.IsSymmetric) (hq : Q.toLinearMap.IsSymmetric)
    (ha : A.toLinearMap.IsSymmetric)
    (hkq : Commute K Q) (hka : Commute K A) (hqa : Commute Q A) :
    ∃ (B : OrthonormalBasis (Fin n) ℂ V) (E m r : Fin n → ℝ),
      (∀ i, K (B i) = (E i : ℂ) • B i) ∧ (∀ i, Q (B i) = (m i : ℂ) • B i) ∧
      (∀ i, A (B i) = (r i : ℂ) • B i) := by
  let T : Axis → V →L[ℂ] V
    | .energy => K
    | .charge => Q
    | .intensity => A
  have hT : ∀ i, (T i).toLinearMap.IsSymmetric := by
    intro i
    cases i
    · exact hk
    · exact hq
    · exact ha
  have hc : ∀ i j, Commute (T i) (T j) := by
    intro i j
    cases i <;> cases j <;>
      first | exact Commute.refl _ | exact hkq | exact hkq.symm | exact hka |
        exact hka.symm | exact hqa | exact hqa.symm
  obtain ⟨B,e,he⟩ := joint_basis hn T hT hc
  exact ⟨B,e .energy,e .charge,e .intensity,he .energy,he .charge,he .intensity⟩

end Squeezing.Axial
