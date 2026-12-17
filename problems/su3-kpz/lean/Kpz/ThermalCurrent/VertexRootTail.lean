import Kpz.ThermalCurrent.VertexRootInput
import Kpz.ThermalCurrent.VertexRootReality

/-!
# From sufficiently large widths to a graded family

It suffices to have a register at each of a sequence of widths
with bounded gaps. Repeating a width, including at the finitely
many earlier indices, is possible because the interchange proof
works for two equal powers.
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

namespace SiteBase

/-- A single member of the sequence after the tracial estimate
has been verified for its normalized gate. -/
structure Member (U : RootBasis S.V L J) (s : ℕ) (ω ρ : L → ℝ)
    (Γ : LongRoots I L) (Γ₀ : LongRoots I₀ L) (C : ℝ) (m : ℕ) (B : ℝ) where
  dim : ℕ
  [pos : NeZero dim]
  A : Rep S.𝔤 (Fin dim)
  R : RootBasis A L J
  aux : AuxInput U R s ω Γ Γ₀
  X : AbsorbingGraph S A
  physical : Nonempty (SiteLevels X.P X.root s m B)
  time : X.M ≤ C * (s:ℝ)^2 * Real.log (2*s)

attribute [instance] Member.pos

end SiteBase

namespace RootInput

variable [Nonempty I] [Nonempty J] [NeZero d] (h : RootInput U ω ρ ν Γ Γ₀)
include h

theorem member {n : ℕ} [NeZero n] {A : Rep S.𝔤 (Fin n)} {R : RootBasis A L J}
    (g : AuxInput U R s ω Γ Γ₀) (hs : 1 ≤ s) (hl : 2*PowerSite.radius ρ ν < s)
    (ha : ∀ {F : Type} [Fintype F] {P : PairSpectrum A S.V F} {root : F}
      {z : ℝ → F → ℂ} (q : P.Labels root z) (Sec : LaxData.Sectors A.T),
      Nonempty (PowerSite P root s ω ρ ν) → Nonempty (PowerDual (A:=A) Sec s Γ₀ ρ) →
      Absorbs (A:=A) Sec (spectralGate q 0) (C*(s:ℝ)^2*Real.log (2*s))) :
    Nonempty (SiteBase.Member U s ω ρ Γ Γ₀ C (m+1) (PowerSite.radius ρ ν)) := by
  obtain ⟨Sec⟩ := h.register g hs
  obtain ⟨F,inst,P,root,wt,_,_,⟨D⟩⟩ := h.physical g hs
  let X : AbsorbingGraph S A :=
    { Sec := Sec, J := F, P := P, root := root, z := (D.chart hl).labels root
      labels := D.phases hl
      M := C*(s:ℝ)^2*Real.log (2*s)
      absorption := ha (D.phases hl) Sec ⟨D⟩ (h.dual g hs Sec) }
  exact ⟨{ dim := n, A := A, R := R, aux := g, X := X, physical := ⟨D.levels⟩, time := le_rfl }⟩

end RootInput

namespace SiteBase

variable [Nonempty I] [Nonempty J] [NeZero d] {χ : L → ℝ} (h : SiteBase U ω ρ χ Γ Γ₀)
include h

theorem reality {n : ℕ} [NeZero n] {A : Rep S.𝔤 (Fin n)} {R : RootBasis A L J}
    (g : AuxInput U R s ω Γ Γ₀) (hs : 1 ≤ s)
    (hy : y ≠ 0) (ht : Test S.V S.h σ (S.V.act y)) (hσ : σ ≠ 0) :
    GradedReal S A := by
  obtain ⟨F,inst,P,wt,q⟩ := g.matching.product (h.auxiliary g hs)
  obtain ⟨x,hx⟩ := h.highest
  obtain ⟨a,ha⟩ := g.highest
  exact graded_real_of_highest h.frame hx (h.auxiliary g hs) ha q hy ht hσ

theorem graded_of_members {B : ℝ} (hB : 0 ≤ B) (hc : 0 < C) {f : ℕ → ℕ} (g : BoundedGaps f)
    (hm : ∀ᶠ s : ℕ in atTop, Nonempty (Member U (f s) ω ρ Γ Γ₀ C m B))
    (hy : y ≠ 0) (ht : Test S.V S.h σ (S.V.act y)) (hσ : σ ≠ 0) :
    ∃ (D : ℕ → ℕ) (_ : ∀ s, NeZero (D s)) (A : ∀ s, Rep S.𝔤 (Fin (D s)))
      (X : ∀ s, 1 ≤ s → AbsorbingGraph S (A s)), GradedHyp X := by
  obtain ⟨s₀,h₀⟩ := eventually_atTop.1 (hm.and g.positive)
  let k := fun s => f (max s₀ s)
  have hk : Monotone k := fun _ _ h => g.mono (max_le_max le_rfl h)
  have hp (s) : 1 ≤ k s := (h₀ _ (le_max_left _ s)).2
  have he : ∀ᶠ s in atTop, k s = f s := by
    filter_upwards [eventually_ge_atTop s₀] with s hs
    exact congrArg f (max_eq_right hs)
  let M : ∀ s : ℕ, Member U (k s) ω ρ Γ Γ₀ C m B :=
    fun s => (h₀ _ (le_max_left _ s)).1.some
  let D := fun s => (M s).dim
  let inst : ∀ s, NeZero (D s) := fun s => (M s).pos
  let A : ∀ s, Rep S.𝔤 (Fin (D s)) := fun s => (M s).A
  let X : ∀ s, 1 ≤ s → AbsorbingGraph S (A s) := fun s _ => (M s).X
  have cols : ∀ᶠ s : ℕ in atTop, PowerColumns (A s) U.rootWeight ρ ((f s:ℝ) • ω) := by
    filter_upwards [he] with s hs
    rw [← hs]
    exact h.columns (M s).aux (hp s)
  refine ⟨D,inst,A,X,PowerFamily.graded_of_levels (X:=X) (m:=m) hB g h.ray ?_ ?_
    h.dual_positive ?_ ?_ ?_ ?_ ?_⟩
  · filter_upwards [cols] with s hs
    exact hs.casimir
  · filter_upwards [he] with s heq hs
    rw [← heq]
    exact (M s).physical
  · filter_upwards [he] with s heq hs
    rw [← heq]
    exact h.dual (M s).aux (hp s) _
  · intro s t _ hst
    exact h.exchange (M s).aux (hp s) (M t).aux (hk hst.le)
  · exact Eventually.of_forall fun s => h.reality (M s).aux (hp s) hy ht hσ
  · refine ⟨2*Fintype.card J,?_⟩
    simpa only [Fintype.card_fin] using PowerColumns.dimension g cols h.ray
  refine ⟨C,hc,?_⟩
  filter_upwards [he,g.positive] with s heq hpos hs
  refine le_trans ?_ (g.time hc hpos)
  rw [← heq]
  exact (M s).time

end SiteBase
end Kpz.ThermalCurrent
