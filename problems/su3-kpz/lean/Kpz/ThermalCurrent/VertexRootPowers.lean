import Kpz.ThermalCurrent.VertexRootRestriction
import Kpz.ThermalRegister.LeviSpectrum

/-!
# Graded rows from single-factor branching data

The only representation data needed at each sufficiently large
power are its highest column and the branching rules for the
power and its dual under the grade-zero subalgebra.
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

open Kpz.ThermalRegister.Casimir

namespace RootInput

variable [Nonempty I] [Nonempty J] [NeZero d]

theorem from_roots (h : RootInput U ω ρ ν Γ Γ₀)
    (hw : FullRank U.rootWeight)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (ht : ∀ i, ∃ j, U.rootWeight j = Γ.γ i)
    {f : ℕ → ℕ} (gaps : BoundedGaps f)
    (ha : ∀ᶠ s : ℕ in atTop,
      ∃ (n : ℕ) (_ : NeZero n) (A : Rep S.𝔤 (Fin n)) (R : RootBasis A L J),
        AuxInput U R (f s) ω Γ Γ₀)
    (hy : y ≠ 0) (hT : Test S.V S.h σ (S.V.act y)) (hσ : σ ≠ 0) :
    ∃ (D : ℕ → ℕ) (_ : ∀ s, NeZero (D s)) (A : ∀ s, Rep S.𝔤 (Fin (D s)))
      (X : ∀ s, 1 ≤ s → AbsorbingGraph S (A s)), GradedHyp X := by
  refine h.graded_of_levi hw hc ht gaps ?_ hy hT hσ
  have hx := direction_act U S.cV_pos.ne' ω
  filter_upwards [ha,gaps.positive] with s hh hs
  obtain ⟨n,nn,A,R,g⟩ := hh
  exact ⟨n,nn,A,R,g,levi_branch_of_table (h.auxiliary g hs) (h.same g hs) hw
    (g.matching.act_linear S.cV_pos.ne' hx) hc (adjointRep_isAdjoint S) g.weights⟩

end RootInput
end Kpz.ThermalCurrent
