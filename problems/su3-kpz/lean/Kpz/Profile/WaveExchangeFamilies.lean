import Kpz.Profile.WaveExchangeFormula
import Kpz.Profile.ScatterPositiveTransport

/-!
# Eigenvectors with prescribed dependence on the spectral parameter
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Filter Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator Topology Kronecker ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ}


open Module WithLp

lemma invariant_test {B : Matrix ι ι ℂ} {W S : Submodule ℂ (ι → ℂ)}
    (hB : B.IsHermitian) (hS : ∀ v ∈ S, B *ᵥ v ∈ S)
    (h : ∀ v : ι → ℂ, v ∈ S → v ≠ 0 → ∀ z : ℝ, B *ᵥ v = (z : ℂ) • v → v ∈ W) :
    S ≤ W := by
  let T := (WithLp.linearEquiv 2 ℂ (ι → ℂ)).toLinearMap
  let L := S.comap T
  have hinv : ∀ v ∈ L, toEuclideanLin B v ∈ L := fun v hv => hS (ofLp v) hv
  have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have eq : (⨆ γ, L ⊓ End.eigenspace (toEuclideanLin B) γ) = L := by
    conv_rhs => rw [← L.map_subtype_top]
    simp only [← Submodule.map_iSup, L.inf_genEigenspace _ hinv]
    congr 1
    simpa only [Submodule.orthogonal_eq_bot_iff] using
      (hs.restrict_invariant hinv).orthogonalComplement_iSup_eigenspaces_eq_bot
  have hl : L ≤ W.comap T := by
    rw [← eq]
    refine iSup_le fun γ w hw => ?_
    obtain ⟨hw₁,hw₂⟩ := Submodule.mem_inf.mp hw
    by_cases h₀ : w = 0
    · rw [h₀]; exact Submodule.zero_mem _
    have hconj := hs.conj_eigenvalue_eq_self (μ := γ)
      (End.hasEigenvalue_of_hasEigenvector (End.hasEigenvector_iff.mpr ⟨hw₂,h₀⟩))
    have he : (γ.re : ℂ) = γ := by
      have hi := congrArg Complex.im hconj
      rw [Complex.conj_im] at hi
      apply Complex.ext
      · exact Complex.ofReal_re _
      rw [Complex.ofReal_im]
      linarith
    apply h (ofLp w) hw₁ ((ofLp_eq_zero 2).ne.mpr h₀) γ.re
    rw [he]
    exact congrArg ofLp (End.mem_eigenspace_iff.mp hw₂)
  exact fun v hv => hl (show toLp 2 v ∈ L from hv)

namespace Chain

def value (L : List ℝ) (x : ℝ) := (L.map (fun z => (z+x)/(z-x))).prod

lemma value_cons (z : ℝ) (L : List ℝ) (x : ℝ) :
    value (z::L) x = (z+x)/(z-x) * value L x := by simp [value]

def space (C : ℝ → Matrix ι ι ℂ) (L : List ℝ) : Submodule ℂ (ι → ℂ) where
  carrier := {v | ∀ x : ℝ, |x| < 1 → C x *ᵥ v = (value L x:ℂ) • v}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw x hx
    rw [mulVec_add,hv x hx,hw x hx,smul_add]
  smul_mem' := by
    intro z v hv x hx
    rw [mulVec_smul,hv x hx,smul_comm]

lemma space_mem {C : ℝ → Matrix ι ι ℂ} {L : List ℝ} {v : ι → ℂ} (h : v ∈ space C L)
    (x : ℝ) (hx : |x| < 1) : C x *ᵥ v = (value L x:ℂ) • v := h x hx

def stage (C : ℝ → Matrix ι ι ℂ) (n : ℕ) :=
  Submodule.span ℂ {v | ∃ L : List ℝ, L.length ≤ n ∧ (∀ z ∈ L, 1 ≤ |z|) ∧ v ∈ space C L}

lemma stage_mono (C : ℝ → Matrix ι ι ℂ) {m n : ℕ} (h : m ≤ n) :
    stage C m ≤ stage C n := by
  apply Submodule.span_mono
  rintro v ⟨L,hL,hZ,hv⟩
  exact ⟨L,hL.trans h,hZ,hv⟩

lemma stable {C : ℝ → Matrix ι ι ℂ} {A : Matrix ι ι ℂ} {L : List ℝ}
    (hc : ∀ x : ℝ, |x| < 1 → Commute (C x) A) :
    ∀ v ∈ space C L, A *ᵥ v ∈ space C L := by
  intro v hv x hx
  rw [mulVec_mulVec,(hc x hx).eq,← mulVec_mulVec,space_mem hv x hx,mulVec_smul]

end Chain


end Kpz.Profile.Scatter
