module

public import Mbl.Localization.Entanglement.LargestPhase
public import Mbl.LateTime.Commutator

/-!
# Evolution in a tensor factorization

Changing the indexing of a fixed finite Hilbert space allows us to study
many bipartitions of the same system. All time evolutions below use the
Schrödinger convention exp(−itH).
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate


variable {I J κ : Type*} [Fintype I] [Fintype J]
    {s : I → κ} {E : I → ℝ}

lemma reindex_relations (e : I ≃ J) (h : Nonresonance.TraceRelations s E) :
    Nonresonance.TraceRelations (s ∘ e.symm) (E ∘ e.symm) := by
  intro c hc i j hij
  have hz : ∑ k, ((c ∘ e) k : ℝ) * E k = 0 := by
    rw [← e.symm.sum_comp (fun k => ((c ∘ e) k : ℝ) * E k)]
    simpa [Function.comp_def] using hc
  simpa using h (c ∘ e) hz (e.symm i) (e.symm j) hij

variable [DecidableEq I] [DecidableEq J] {U H : Matrix I I ℂ}

/-- Transport a unitary to a different indexing of the same Hilbert space. -/
lemma reindex_unitary (e : I ≃ J) (hu : U ∈ unitary (Matrix I I ℂ)) :
    reindex e e U ∈ unitary (Matrix J J ℂ) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_reindex,
    ← coe_reindexAlgEquiv ℂ ℂ, ← map_mul, ← map_mul,
    ← star_eq_conjTranspose, (Unitary.mem_iff.mp hu).1, (Unitary.mem_iff.mp hu).2, map_one]
  exact ⟨rfl,rfl⟩

omit [Fintype I] [Fintype J] in
lemma reindex_diag (e : I ≃ J) (z : I → ℂ) :
    reindex e e (diagonal z) = diagonal (z ∘ e.symm) := by
  ext i j
  simp [diagonal_apply]

/-- Spectral expansion of the actual matrix exponential on any cut. -/
theorem spectral_cut (e : I ≃ J) (hu : U ∈ unitary (Matrix I I ℂ))
    (he : coords U H = realDiag E) (t : ℝ) :
    reindex e e (propagator H (-t)) =
      reindex e e U * diagonal (fun j => phase (-E (e.symm j)) t) * (reindex e e U)ᴴ := by
  rw [← coords_inv hu (propagator H (-t)), coords_propagator hu, he,
    propagator_realDiag, coords, star_star, star_eq_conjTranspose,
    ← coe_reindexAlgEquiv ℂ ℂ, map_mul, map_mul]
  simp only [coe_reindexAlgEquiv, reindex_diag, conjTranspose_reindex,
    Function.comp_def, phase, neg_mul, mul_neg]

theorem evolution_unitary (e : I ≃ J) (hu : U ∈ unitary (Matrix I I ℂ))
    (he : coords U H = realDiag E) (t : ℝ) :
    reindex e e (propagator H (-t)) ∈ unitary (Matrix J J ℂ) :=
  reindex_unitary e (propagator_unitary (hermitian_of_levels hu he).isSelfAdjoint _)

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

/-- The Choi vector of the evolution is a phase sum of the vectorized
spectral projectors in this tensor factorization. -/
theorem choi_wave (e : I ≃ L × R) (hu : U ∈ unitary (Matrix I I ℂ))
    (he : coords U H = realDiag E) (t : ℝ) :
    choi (reindex e e (propagator H (-t))) =
      Moment.wave (slice (reindex e e U)) (E ∘ e.symm) t := by
  rw [spectral_cut e hu he, choi_expansion]
  rfl

lemma slice_orthogonal_weight {V : Matrix (L × R) (L × R) ℂ}
    (hv : V ∈ unitary (Matrix (L × R) (L × R) ℂ)) :
    Moment.Orthogonal (slice V) (fun _ => (Fintype.card (L × R):ℝ)⁻¹) := by
  intro z
  rw [slice_orthogonal hv, div_eq_mul_inv, Finset.sum_mul]

end Mbl.Localization.Entanglement
