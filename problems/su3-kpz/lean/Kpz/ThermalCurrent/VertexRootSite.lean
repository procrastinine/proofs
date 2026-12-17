import Kpz.ThermalCurrent.VertexRootPowers
import Kpz.ThermalCurrent.VertexRootBranch
import Kpz.ThermalCurrent.VertexRootHalf

/-!
# Physical branching and a ray of highest columns

The physical site is tested for a single Levi constituent at each
grade. The auxiliary powers need only their highest columns when
there is a covering by long roots in each direction. Both coverings
are checked in the fixed physical root system.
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

open Kpz.ThermalRegister.Casimir Branching

structure SiteRay (U : RootBasis V L J) (ω ρ : L → ℝ) {m : ℕ}
    (ν : Fin (m+1) → L → ℝ) : Prop where
  frame : RootFrame U ρ
  highest : ∃ x, U.HighestColumn (ν 0) x
  full : FullRank U.rootWeight
  grades : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1
  long : ∃ j, ω ⬝ᵥ U.rootWeight j = 1 ∧ U.rootWeight j ⬝ᵥ U.rootWeight j = 2
  labels : ∀ i, ω ⬝ᵥ (ν 0 - ν i) = (i.val : ℝ)
  simple : ∀ η, Module.finrank ℂ (U.leviHighest U.H U.E ω η) ≤ 1
  weights : ∀ η, 0 < Module.finrank ℂ (U.leviHighest U.H U.E ω η) → ∃ i, η = ν i

namespace SiteBase

variable [Nonempty J]

omit [Fintype I] [Fintype I₀] in
theorem of_covers {χ : L → ℝ} (hd : RootFrame U ρ)
    (hh : ∃ x, U.HighestColumn χ x)
    (hc : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (q : Cover U.rootWeight ω Γ false) (q₀ : Cover U.rootWeight ω Γ₀ true) :
    SiteBase U ω ρ χ Γ Γ₀ := by
  refine ⟨hd,hh,?_,?_,?_,?_⟩
  · intro j
    rcases hc j with hj | hj <;> rw [hj] <;> norm_num
  · exact fun i => by rw [← q.root]; exact q.grade i
  · exact fun i => by rw [← q.root]; exact half_nonneg hd hc (q.grade i) (q.length i)
  exact fun i => by rw [← q₀.root]; exact half_nonneg hd hc (q₀.grade i) (q₀.length i)

theorem make_aux [Nonempty I] {χ : L → ℝ} (h : SiteBase U ω ρ χ Γ Γ₀)
    (q : Cover U.rootWeight ω Γ false) (q₀ : Cover U.rootWeight ω Γ₀ true)
    {A : Rep S.𝔤 (Fin n)} {R : RootBasis A L J} {X : Matrix (Fin n) Unit ℂ}
    (hc' : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hs : 1 ≤ s) (hg : Matching R S.V U.H U.E) (hx : R.HighestColumn ((s:ℝ) • ω) X) :
    AuxInput U R s ω Γ Γ₀ := by
  have hn : A.cT ≠ 0 := Reduction.nontrivial hx
    (smul_ne_zero (by positivity) h.nonzero)
  have hd := hg.frame h.frame hn
  have he := hg.same h.frame.positive.ne' hd.faithful
  have hc : ∀ j, ω ⬝ᵥ R.rootWeight j = 0 ∨ ω ⬝ᵥ R.rootWeight j = 1 := by
    rw [he]
    exact hc'
  obtain ⟨h₁,h₂⟩ := Branching.ordinary (Γ:=Γ) (by rw [he]; exact q) hd hc hx
  obtain ⟨h₃,h₄⟩ := Branching.dual (Γ:=Γ₀) (by rw [he]; exact q₀) hd hc hx
  exact ⟨hg,⟨X,hx⟩,h₁,h₂,h₃,h₄⟩

end SiteBase

namespace SiteRay

variable [Nonempty J]

omit [Fintype I] [Fintype I₀] in
theorem input (h : SiteRay U ω ρ ν)
    (q : Cover U.rootWeight ω Γ false) (q₀ : Cover U.rootWeight ω Γ₀ true) :
    RootInput U ω ρ ν Γ Γ₀ :=
  ⟨SiteBase.of_covers h.frame h.highest h.grades q q₀,h.labels,h.simple,h.weights⟩

theorem auxiliary [Nonempty I] (h : SiteRay U ω ρ ν)
    (q : Cover U.rootWeight ω Γ false) (q₀ : Cover U.rootWeight ω Γ₀ true)
    {A : Rep S.𝔤 (Fin n)} {R : RootBasis A L J} {X : Matrix (Fin n) Unit ℂ}
    (hs : 1 ≤ s) (hg : Matching R S.V U.H U.E) (hx : R.HighestColumn ((s:ℝ) • ω) X) :
    AuxInput U R s ω Γ Γ₀ :=
  (h.input q q₀).make_aux q q₀ h.grades hs hg hx

theorem of_covers [NeZero d] (h : SiteRay U ω ρ ν)
    (q : Cover U.rootWeight ω Γ false) (q₀ : Cover U.rootWeight ω Γ₀ true)
    {f : ℕ → ℕ} (gaps : BoundedGaps f)
    (ha : ∀ᶠ s : ℕ in atTop,
      ∃ (n : ℕ) (_ : NeZero n) (A : Rep S.𝔤 (Fin n)) (R : RootBasis A L J),
        Matching R S.V U.H U.E ∧ ∃ X, R.HighestColumn ((f s:ℝ) • ω) X)
    (hy : y ≠ 0) (hT : Test S.V S.h σ (S.V.act y)) (hσ : σ ≠ 0) :
    ∃ (D : ℕ → ℕ) (_ : ∀ s, NeZero (D s)) (A : ∀ s, Rep S.𝔤 (Fin (D s)))
      (X : ∀ s, 1 ≤ s → AbsorbingGraph S (A s)), GradedHyp X := by
  obtain ⟨j,hj,_⟩ := h.long
  obtain ⟨i,_⟩ := q.step j hj
  have : Nonempty I := ⟨i⟩
  refine (h.input q q₀).from_roots h.full h.grades
    (fun k => ⟨q.index k,q.root k⟩) gaps ?_ hy hT hσ
  filter_upwards [ha,gaps.positive] with s hh hs
  obtain ⟨n,nn,A,R,hg,X,hx⟩ := hh
  exact ⟨n,nn,A,R,h.auxiliary q q₀ hs hg hx⟩

end SiteRay
end Kpz.ThermalCurrent
