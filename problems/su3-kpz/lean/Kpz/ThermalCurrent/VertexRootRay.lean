import Kpz.ThermalCurrent.VertexRootSite
import Kpz.ThermalCurrent.VertexRootCascade

/-!
# A site with one constituent per grade

The cominuscule grading by itself produces the two coverings by long
roots. Consequently, beyond the fixed physical data, a ray of highest
columns at bounded gaps suffices for the whole graded construction.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Reduction Kpz.ThermalVertex Kpz.ThermalRegister

variable {I I₀ L J : Type} [Fintype I] [Fintype I₀] [Fintype L] [Fintype J]
    {m s t : ℕ} {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {Γ : LongRoots I L} {Γ₀ : LongRoots I₀ L}
    {U : RootBasis V L J} {W : Rep G (Fin n)} {R : RootBasis W L J}

variable {S : Kpz.LaxFamily.Setting N d} {U : RootBasis S.V L J}
    {C σ : ℝ} {y : Fin N → ℝ}

namespace SiteRay

theorem graded [NeZero d] (h : SiteRay U ω ρ ν)
    {f : ℕ → ℕ} (gaps : BoundedGaps f)
    (ha : ∀ᶠ s : ℕ in atTop,
      ∃ (n : ℕ) (_ : NeZero n) (A : Rep S.𝔤 (Fin n)) (R : RootBasis A L J),
        Matching R S.V U.H U.E ∧ ∃ X, R.HighestColumn ((f s:ℝ) • ω) X)
    (hy : y ≠ 0) (hT : Test S.V S.h σ (S.V.act y)) (hσ : σ ≠ 0) :
    ∃ (D : ℕ → ℕ) (_ : ∀ s, NeZero (D s)) (A : ∀ s, Rep S.𝔤 (Fin (D s)))
      (X : ∀ s, 1 ≤ s → AbsorbingGraph S (A s)), GradedHyp X := by
  have : Nonempty J := ⟨h.long.choose⟩
  obtain ⟨I,inst,Γ,⟨q⟩⟩ := Branching.cover h.frame h.grades h.long false
  obtain ⟨I₀,inst₀,Γ₀,⟨q₀⟩⟩ := Branching.cover h.frame h.grades h.long true
  exact h.of_covers q q₀ gaps ha hy hT hσ

end SiteRay
end Kpz.ThermalCurrent
