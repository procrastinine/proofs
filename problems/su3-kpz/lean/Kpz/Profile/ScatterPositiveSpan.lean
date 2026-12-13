import Kpz.Profile.ScatterJointSpectrum

/-!
# The subspace of positive eigenvectors

If the eigenvectors with positive eigenvalues span the auxiliary
space, the form is positive definite. A matrix of auxiliary operators
preserves this span when its flattened matrix sends each lifted
positive eigenvector into the same span on the enlarged space.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.Lax
open scoped ComplexOrder

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  {V : Matrix ι ι ℂ} {Y : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}

def positiveSpan (V : Matrix ι ι ℂ) : Submodule ℂ (ι → ℂ) :=
  Submodule.span ℂ {v | ∃ μ : ℝ, 0 < μ ∧ V *ᵥ v = (μ : ℂ) • v}

lemma positiveSpan_mem {μ : ℝ} (hμ : 0 < μ) {v : ι → ℂ} (hv : V *ᵥ v = (μ : ℂ) • v) :
    v ∈ positiveSpan V := Submodule.subset_span ⟨μ, hμ, hv⟩

lemma positiveSpan_orthogonal (hV : V.IsHermitian) {ν : ℝ} (hν : ν ≤ 0)
    {w : ι → ℂ} (hw : V *ᵥ w = (ν : ℂ) • w) :
    ∀ v ∈ positiveSpan V, star w ⬝ᵥ v = 0 := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨μ, hμ, hv⟩ := hv
    have h := dot_mulVec_conj V v w
    rw [hV.eq, hw, hv, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
    exact (mul_eq_zero.mp (by rw [sub_mul, h, sub_self] :
      ((ν : ℂ) - μ) * (star w ⬝ᵥ v) = 0)).resolve_left
      (sub_ne_zero.mpr (Complex.ofReal_injective.ne (hν.trans_lt hμ).ne))
  | zero => simp
  | add p q _ _ hp hq => rw [dotProduct_add, hp, hq, add_zero]
  | smul c p _ hp => rw [dotProduct_smul, hp, smul_zero]

lemma positiveSpan_full (hV : V.IsHermitian) (hf : ∀ v, v ∈ positiveSpan V) : V.PosDef := by
  rw [hV.posDef_iff_eigenvalues_pos]
  intro i
  by_contra! hn
  have he : V *ᵥ (hV.eigenvectorBasis i).ofLp =
      (hV.eigenvalues i : ℂ) • (hV.eigenvectorBasis i).ofLp := by
    rw [hV.mulVec_eigenvectorBasis, Complex.coe_smul]
  have hz := dotProduct_star_self_eq_zero.mp (positiveSpan_orthogonal hV hn he _ (hf _))
  exact (hV.eigenvectorBasis.orthonormal.ne_zero i) ((WithLp.ofLp_eq_zero 2).mp hz)

lemma positiveSpan_stable (h : ∀ i j, ∀ v : ι → ℂ, ∀ μ : ℝ, 0 < μ →
    V *ᵥ v = (μ : ℂ) • v → Y i j *ᵥ v ∈ positiveSpan V) :
    Stable (positiveSpan V) Y := by
  intro i j v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨μ, hμ, hv⟩ := hv
    exact h i j v μ hμ hv
  | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
  | add p q _ _ hp hq => rw [mulVec_add]; exact Submodule.add_mem _ hp hq
  | smul c p _ hp => rw [mulVec_smul]; exact Submodule.smul_mem _ c hp

lemma positiveSpan_commute (h : Intertwines V Y Y) : Stable (positiveSpan V) Y := by
  apply positiveSpan_stable
  intro i j v μ hμ hv
  apply positiveSpan_mem hμ
  rw [mulVec_mulVec, h, ← mulVec_mulVec, hv, mulVec_smul]

lemma component_aux (i : Fin d) (V : Matrix ι ι ℂ) (v : ι × Fin d → ℂ) :
    siteComponent i (auxHom ι (Fin d) V *ᵥ v) = V *ᵥ siteComponent i v := by
  funext p
  simp [siteComponent, auxHom_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.one_apply]

lemma component_column (i j : Fin d) (v : ι → ℂ) :
    siteComponent i (flatten Y *ᵥ pairVector v (Pi.single j 1)) = Y i j *ᵥ v := by
  funext p
  simp [siteComponent, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, pairVector,
    Pi.single_apply, flatten_apply]

lemma component_positive (i : Fin d) {v : ι × Fin d → ℂ}
    (hv : v ∈ positiveSpan (auxHom ι (Fin d) V)) : siteComponent i v ∈ positiveSpan V := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨μ, hμ, hv⟩ := hv
    apply positiveSpan_mem hμ
    rw [← component_aux, hv, map_smul]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add p q _ _ hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | smul c p _ hp => rw [map_smul]; exact Submodule.smul_mem _ c hp

lemma positiveSpan_flatten (h : ∀ v, ∀ μ : ℝ, 0 < μ →
    auxHom ι (Fin d) V *ᵥ v = (μ : ℂ) • v →
    flatten Y *ᵥ v ∈ positiveSpan (auxHom ι (Fin d) V)) :
    Stable (positiveSpan V) Y := by
  apply positiveSpan_stable
  intro i j v μ hμ hv
  rw [← component_column]
  apply component_positive
  apply h _ μ hμ
  rw [pairVector_aux, hv]
  exact (tensorLeft _).map_smul _ _

end Kpz.Profile.Scatter
