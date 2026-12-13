import Kpz.Profile.ScatterCreation

/-!
# Choosing simultaneous eigenvectors in a stable subspace

A finite family of commuting operators over the complex numbers has a
common eigenvector on every nonzero subspace it preserves. We also use
an eigenvector whose eigenvalue has least real part on such a subspace.
-/

noncomputable section

open Matrix Module

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] {H : Matrix ι ι ℂ} {W : Submodule ℂ (ι → ℂ)}

def eigenvaluesIn (H : Matrix ι ι ℂ) (W : Submodule ℂ (ι → ℂ)) :=
  {z : ℂ | ∃ v ∈ W, v ≠ 0 ∧ H *ᵥ v = z • v}

lemma eigenvaluesIn_finite (H : Matrix ι ι ℂ) (W : Submodule ℂ (ι → ℂ)) :
    (eigenvaluesIn H W).Finite := by
  apply (End.finite_hasEigenvalue H.mulVecLin).subset
  rintro z ⟨v, _, hv, he⟩
  exact End.hasEigenvalue_of_hasEigenvector
    (x := v) (End.hasEigenvector_iff.mpr ⟨End.mem_eigenspace_iff.mpr he, hv⟩)

lemma eigenvaluesIn_nonempty (hw : W ≠ ⊥) (hs : ∀ v ∈ W, H *ᵥ v ∈ W) :
    (eigenvaluesIn H W).Nonempty := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw
  let T : End ℂ W := H.mulVecLin.restrict hs
  obtain ⟨z,hz⟩ := T.exists_eigenvalue
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  refine ⟨z, v, v.property, ?_, ?_⟩
  · exact fun e => hv.2 (Subtype.ext e)
  exact congrArg (fun y : W => y.val) hv.apply_eq_smul

lemma least_eigenvalue (hw : W ≠ ⊥) (hs : ∀ v ∈ W, H *ᵥ v ∈ W) :
    ∃ z ∈ eigenvaluesIn H W, ∀ y ∈ eigenvaluesIn H W, z.re ≤ y.re := by
  classical
  have h := eigenvaluesIn_finite H W
  obtain ⟨z₀,h₀⟩ := eigenvaluesIn_nonempty hw hs
  obtain ⟨z,hz,hm⟩ := h.toFinset.exists_min_image Complex.re ⟨z₀, h.mem_toFinset.mpr h₀⟩
  exact ⟨z, h.mem_toFinset.mp hz, fun y hy => hm y (h.mem_toFinset.mpr hy)⟩

variable {d : Type} [Fintype d]

lemma common_eigenvector (T : d → Matrix ι ι ℂ)
    (hc : ∀ i j, Commute (T i) (T j)) (hw : W ≠ ⊥)
    (hs : ∀ i, ∀ v ∈ W, T i *ᵥ v ∈ W) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ i, ∃ z : ℂ, T i *ᵥ v = z • v := by
  classical
  suffices h : ∀ I : Finset d, ∃ v ∈ W, v ≠ 0 ∧ ∀ i ∈ I, ∃ z : ℂ, T i *ᵥ v = z • v by
    simpa using h Finset.univ
  intro I
  induction I using Finset.induction_on generalizing W with
  | empty =>
    obtain ⟨v,hv,hv₀⟩ := (Submodule.ne_bot_iff W).mp hw
    exact ⟨v, hv, hv₀, by simp⟩
  | @insert i I _ ih =>
    obtain ⟨z,v,hv,hv₀,he⟩ := eigenvaluesIn_nonempty hw (hs i)
    let V := W ⊓ End.eigenspace (T i).mulVecLin z
    have hv' : V ≠ ⊥ := (Submodule.ne_bot_iff V).mpr
      ⟨v, ⟨hv, End.mem_eigenspace_iff.mpr he⟩, hv₀⟩
    have hs' (j) (x) (hx : x ∈ V) : T j *ᵥ x ∈ V := by
      have he' : T i *ᵥ x = z • x := End.mem_eigenspace_iff.mp hx.2
      refine ⟨hs j x hx.1, End.mem_eigenspace_iff.mpr ?_⟩
      rw [Matrix.mulVecLin_apply, mulVec_mulVec, (hc i j).eq, ← mulVec_mulVec, he', mulVec_smul]
    obtain ⟨x,hx,hx₀,hall⟩ := ih hv' hs'
    refine ⟨x, hx.1, hx₀, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with hji | hj
    · subst j
      exact ⟨z, End.mem_eigenspace_iff.mp hx.2⟩
    exact hall _ hj

end Kpz.Profile.Scatter
