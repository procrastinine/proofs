import Kpz.ThermalCurrent.VertexRootExtreme
import Kpz.ThermalCurrent.VertexRootGraded
import Kpz.ThermalRegister.RootGrading
import Kpz.ThermalRegister.RootKilling
import Kpz.ThermalRegister.RootLine

/-!
# Automatic adjoint labels for a cominuscule ray

The adjoint representation has grades minus one, zero and one.
The overlap lemma identifies each outer grade with a single
possible Levi highest weight. This gives one finite list that
works for every auxiliary power, even though its decomposition
against the adjoint representation may change with the power.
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

namespace SiteBase

variable [Nonempty I] [Nonempty J] [NeZero d]
    {B : Rep S.𝔤 (Fin N)} {x : Fin N → ℝ}
    {T : Type} {μ : T → L → ℝ}
    {A : Rep S.𝔤 (Fin n)} {R : RootBasis A L J}

theorem adjoint_product [NeZero n] {χ : L → ℝ} (h : SiteBase U ω ρ χ Γ Γ₀)
    (g : AuxInput U R s ω Γ Γ₀) (hs : 1 ≤ s)
    (hb : IsAdjoint B)
    (hl : ∀ η, 0 < Module.finrank ℂ
      (U.leviHighest (Extreme.cartan U B) (Extreme.raiseOp U B) ω η) → ∃ i, η = μ i) :
    ∃ (F : Type) (_ : Fintype F) (Q : PairSpectrum A B F),
      Nonempty (PowerSpectrum Q s ω ρ μ S.𝔤.Cadj) := by
  have : NeZero N := ⟨S.N_pos.ne'⟩
  obtain ⟨X,hX⟩ := g.highest
  have hh := h.auxiliary g hs
  have q := Extreme.matching (B:=B) S.cV_pos.ne' g.matching
  obtain ⟨F,inst,Q,wt,D⟩ := q.product hh
  refine ⟨F,inst,Q,?_⟩
  rw [← adjoint_size (S:=S) hb]
  refine PowerPair.fixed hh hX D (fun η => ?_)
  rw [PowerPair.levi_same (h.same g hs) hs]
  exact hl η

end SiteBase

namespace RootInput

variable [Nonempty I] [Nonempty J] [NeZero d]

theorem graded_of_levi (h : RootInput U ω ρ ν Γ Γ₀)
    (hw : FullRank U.rootWeight)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (ht : ∀ i, ∃ j, U.rootWeight j = Γ.γ i)
    {f : ℕ → ℕ} (gaps : BoundedGaps f)
    (ha : ∀ᶠ s : ℕ in atTop,
      ∃ (n : ℕ) (_ : NeZero n) (A : Rep S.𝔤 (Fin n)) (R : RootBasis A L J),
        AuxInput U R (f s) ω Γ Γ₀ ∧ ∃ (T : Type) (_ : Fintype T),
        Nonempty (LeviBranch A (adjointRep S) (direction U ω) (f s) Γ
          (gradeRoots U.rootWeight ω 0) ω (gradeHalf U.rootWeight ω) T))
    (hy : y ≠ 0) (hT : Test S.V S.h σ (S.V.act y)) (hσ : σ ≠ 0) :
    ∃ (D : ℕ → ℕ) (_ : ∀ s, NeZero (D s)) (A : ∀ s, Rep S.𝔤 (Fin (D s)))
      (X : ∀ s, 1 ≤ s → AbsorbingGraph S (A s)), GradedHyp X := by
  have hx := direction_act U S.cV_pos.ne' ω
  have r := grading_roots (S:=S) h.frame hw h.ray hc h.pairing ht
  have hb := adjointRep_isAdjoint S
  let Z := (adjointRep S).act (direction U ω)
  have hz : Z*Z*Z=Z := by
    dsimp only [Z]
    rw [adjoint_act hb]
    exact grade_cubic S.cV_pos.ne' hx hc
  obtain ⟨T,inst,μ,hl,hm,ho⟩ := Extreme.support S.cV_pos.ne' hx hz hc
  refine h.graded r hm ho hb hz (direction_pair h.frame hw hx hx) gaps ?_ hy hT hσ
  filter_upwards [ha,gaps.positive] with s hh hs
  obtain ⟨n,nn,A,R,g,hb'⟩ := hh
  obtain ⟨X,hX⟩ := g.highest
  refine ⟨n,nn,A,R,g,?_,hb',h.adjoint_product g hs hb hl⟩
  exact highest_line (h.auxiliary g hs).positive.ne'
    (g.matching.act_linear S.cV_pos.ne' hx) hX

end RootInput
end Kpz.ThermalCurrent
