import Kpz.Profile.ScatterSiteAction

/-!
# Simultaneous eigenvectors in the matrix convention

To test whether the eigenspace of one matrix lies in a subspace, it
suffices to check the common eigenvectors with a commuting Hermitian
matrix. We use this in the ordinary function model of vectors, where
the entrywise action of an auxiliary matrix has a simple formula.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Module WithLp

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
  {μ : ℂ} {W : Submodule ℂ (ι → ℂ)}

lemma eigenspace_test (hB : B.IsHermitian) (hAB : Commute A B)
    (h : ∀ v : ι → ℂ, v ≠ 0 → A *ᵥ v = μ • v →
      ∀ z : ℝ, B *ᵥ v = (z : ℂ) • v → v ∈ W)
    {v : ι → ℂ} (hv : A *ᵥ v = μ • v) : v ∈ W := by
  let S := W.comap (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap
  have hc : Commute (toEuclideanLin A) (toEuclideanLin B) :=
    hAB.map (Matrix.toLpLinAlgEquiv 2)
  have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have h₁ : End.eigenspace (toEuclideanLin A) μ ≤ S := by
    rw [← hs.iSup_eigenspace_inf_eigenspace_of_commute hc]
    refine iSup_le fun γ w hw => ?_
    obtain ⟨hwa, hwb⟩ := Submodule.mem_inf.mp hw
    by_cases h₀ : w = 0
    · rw [h₀]
      exact S.zero_mem
    have hconj := hs.conj_eigenvalue_eq_self (μ := γ)
      (End.hasEigenvalue_of_hasEigenvector
        (End.hasEigenvector_iff.mpr ⟨hwb, h₀⟩))
    have he : (γ.re : ℂ) = γ := by
      have hi := congrArg Complex.im hconj
      rw [Complex.conj_im] at hi
      apply Complex.ext
      · exact Complex.ofReal_re _
      rw [Complex.ofReal_im]
      linarith
    apply h (ofLp w) ((ofLp_eq_zero 2).ne.mpr h₀) _ γ.re
    · rw [he]
      exact congrArg ofLp (End.mem_eigenspace_iff.mp hwb)
    exact congrArg ofLp (End.mem_eigenspace_iff.mp hwa)
  exact h₁ (show toLp 2 v ∈ End.eigenspace (toEuclideanLin A) μ from
    End.mem_eigenspace_iff.mpr (congrArg (toLp 2) hv))

lemma hermitian_test (hB : B.IsHermitian)
    (h : ∀ v : ι → ℂ, v ≠ 0 → ∀ z : ℝ, B *ᵥ v = (z : ℂ) • v → v ∈ W)
    (v : ι → ℂ) : v ∈ W :=
  eigenspace_test (A := 1) (μ := 1) hB (Commute.one_left _)
    (fun w hw _ => h w hw) (by rw [one_mulVec, one_smul])

lemma common_test (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : Commute A B)
    (h : ∀ v : ι → ℂ, v ≠ 0 → ∀ a b : ℝ,
      A *ᵥ v = (a : ℂ) • v → B *ᵥ v = (b : ℂ) • v → v ∈ W)
    (v : ι → ℂ) : v ∈ W := by
  apply hermitian_test hA _ v
  intro w _ a ha
  exact eigenspace_test hB hAB (fun u hu hx b hy => h u hu a b hx hy) ha

lemma common_ext {X Y : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : Commute A B)
    (h : ∀ v : ι → ℂ, v ≠ 0 → ∀ a b : ℝ,
      A *ᵥ v = (a : ℂ) • v → B *ᵥ v = (b : ℂ) • v → X *ᵥ v = Y *ᵥ v) :
    X = Y := by
  apply Matrix.ext_of_mulVec_single
  intro i
  exact common_test (W := LinearMap.eqLocus X.mulVecLin Y.mulVecLin) hA hB hAB h (Pi.single i 1)

end Kpz.Profile.Scatter
