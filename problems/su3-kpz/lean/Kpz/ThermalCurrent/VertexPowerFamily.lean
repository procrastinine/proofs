import Kpz.ThermalCurrent.VertexPowerDual
import Kpz.ThermalCurrent.VertexRootLevels
import Kpz.ThermalCurrent.VertexPowerSpectrum
import Kpz.ThermalCurrent.VertexPowerLabels

/-!
# Families from highest-weight data

The regular graded conditions follow from the Casimir formula on
a dominant ray and the three tensor products with a fixed site,
the dual representation and another power. Reality, dimension and
the tracial absorption time can be supplied independently.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Filter Sparse Kpz.ThermalRegister Kpz.ThermalVertex

variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ s, Fintype (ι s)] [∀ s, DecidableEq (ι s)] [∀ s, Nonempty (ι s)]
    {A₀ : ∀ s, Rep S.𝔤 (ι s)} {X : ∀ s, 1 ≤ s → AbsorbingGraph S (A₀ s)}
    {τ β : ℝ} {y v : Fin N → ℝ}

variable {L I : Type} [Fintype L] [Fintype I] {m : ℕ}
    {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ} {Γ : LongRoots I L}

/-- The three products have different roles. The site product gives
the grades, the dual product gives the sector coordinates for the
buffer estimate, and two distinct powers give the interchange. -/
structure PowerFamily (X : ∀ s, 1 ≤ s → AbsorbingGraph S (A₀ s))
    (ω ρ : L → ℝ) (ν : Fin (m+1) → L → ℝ) (Γ : LongRoots I L) : Prop where
  ray : DominantRay ω ρ
  casimir : ∀ᶠ s : ℕ in atTop, (N:ℝ)*(A₀ s).cT = rootCasimir ρ ((s:ℝ) • ω)
  physical : ∀ᶠ s in atTop, ∀ hs,
    Nonempty (PowerSite (X s hs).P (X s hs).root s ω ρ ν)
  positive : ∀ i, 0 ≤ ρ ⬝ᵥ Γ.γ i
  dual : ∀ᶠ s in atTop, ∀ hs,
    Nonempty (PowerDual (A:=A₀ s) (X s hs).Sec s Γ ρ)
  products : ∀ s t, 1 ≤ s → s < t → ∃ (J : Type) (_ : Fintype J)
    (Q : PairSpectrum (A₀ s) (A₀ t) J), Nonempty (Cominuscule Q s t I L)

namespace PowerFamily

variable (h : PowerFamily X ω ρ ν Γ)
include h

theorem growth : 0 < DominantRay.lo N ω ∧ ∀ᶠ s : ℕ in atTop,
    DominantRay.lo N ω * s^2 ≤ (A₀ s).cT ∧ (A₀ s).cT ≤ DominantRay.hi N ω ρ * s^2 :=
  h.ray.family h.casimir

omit h in
theorem graded_of_levels {f : ℕ → ℕ} {B : ℝ} (hB : 0 ≤ B) (g : BoundedGaps f)
    (ray : DominantRay ω ρ)
    (casimir : ∀ᶠ s : ℕ in atTop, (N:ℝ)*(A₀ s).cT = rootCasimir ρ ((f s:ℝ) • ω))
    (physical : ∀ᶠ s in atTop, ∀ hs,
      Nonempty (SiteLevels (X s hs).P (X s hs).root (f s) m B))
    (positive : ∀ i, 0 ≤ ρ ⬝ᵥ Γ.γ i)
    (dual : ∀ᶠ s in atTop, ∀ hs,
      Nonempty (PowerDual (A:=A₀ s) (X s hs).Sec (f s) Γ ρ))
    (exchange : ∀ s t, 1 ≤ s → s < t → AuxiliaryPair (A₀ s) (A₀ t))
    (hr : ∀ᶠ s in atTop, GradedReal S (A₀ s))
    (hd : ∃ p : ℕ, ∀ᶠ s : ℕ in atTop, Fintype.card (ι s) ≤ (s+1)^p)
    (ha : ∃ T : ℝ, 0 < T ∧ ∀ᶠ s : ℕ in atTop, ∀ hs,
      (X s hs).M ≤ T*(s:ℝ)^2*Real.log (2*s)) :
    GradedHyp X where
  growth := g.growth ray casimir
  grades := by
    obtain ⟨b,hb⟩ := g.gap
    refine ⟨1,B + (b:ℝ)*m,m,one_pos,
      add_nonneg hB (by positivity),?_⟩
    filter_upwards [physical] with s hs h'
    obtain ⟨D⟩ := hs h'
    refine ⟨D.grade,D.top,D.steps,D.card,fun j => ?_⟩
    rw [one_mul]
    exact D.near (g.le s) (hb s) j
  reality := hr
  dimension := hd
  dual := by
    refine ⟨I,inferInstance,1,DualRoots.origin Γ ρ,one_pos,DualRoots.positive positive,?_⟩
    filter_upwards [eventually_ge_atTop 1,dual] with s hs h'
    obtain ⟨D⟩ := h' hs
    obtain ⟨Sec,e,hc,⟨c⟩⟩ := D.chart
    exact ⟨Sec,e,hc,⟨⟨c.pos, fun j i => (c.bound j i).trans (g.le s), c.step, c.gap⟩⟩⟩
  absorption := ha
  exchange := exchange

omit h in
theorem graded_of_exchange {f : ℕ → ℕ} (g : BoundedGaps f)
    (ray : DominantRay ω ρ)
    (casimir : ∀ᶠ s : ℕ in atTop, (N:ℝ)*(A₀ s).cT = rootCasimir ρ ((f s:ℝ) • ω))
    (physical : ∀ᶠ s in atTop, ∀ hs,
      Nonempty (PowerSite (X s hs).P (X s hs).root (f s) ω ρ ν))
    (positive : ∀ i, 0 ≤ ρ ⬝ᵥ Γ.γ i)
    (dual : ∀ᶠ s in atTop, ∀ hs,
      Nonempty (PowerDual (A:=A₀ s) (X s hs).Sec (f s) Γ ρ))
    (exchange : ∀ s t, 1 ≤ s → s < t → AuxiliaryPair (A₀ s) (A₀ t))
    (hr : ∀ᶠ s in atTop, GradedReal S (A₀ s))
    (hd : ∃ p : ℕ, ∀ᶠ s : ℕ in atTop, Fintype.card (ι s) ≤ (s+1)^p)
    (ha : ∃ T : ℝ, 0 < T ∧ ∀ᶠ s : ℕ in atTop, ∀ hs,
      (X s hs).M ≤ T*(s:ℝ)^2*Real.log (2*s)) :
    GradedHyp X := by
  refine graded_of_levels (m:=m+1) (PowerSite.radius_nonneg ρ ν) g ray casimir ?_
    positive dual exchange hr hd ha
  filter_upwards [physical] with s hs h'
  exact ⟨(hs h').some.levels⟩

theorem graded
    (hr : ∀ᶠ s in atTop, GradedReal S (A₀ s))
    (hd : ∃ p : ℕ, ∀ᶠ s : ℕ in atTop, Fintype.card (ι s) ≤ (s+1)^p)
    (ha : ∃ T : ℝ, 0 < T ∧ ∀ᶠ s : ℕ in atTop, ∀ hs,
      (X s hs).M ≤ T*(s:ℝ)^2*Real.log (2*s)) :
    GradedHyp X := by
  refine graded_of_exchange BoundedGaps.identity h.ray h.casimir h.physical h.positive h.dual ?_ hr hd ha
  intro s t hs ht
  obtain ⟨J,inst,Q,⟨D⟩⟩ := h.products s t hs ht
  exact AuxiliaryPair.of_cominuscule D

theorem graded_of_weyl {F : Type} [Fintype F] {roots : F → L → ℝ}
    (hp : ∀ i, 0 < ρ ⬝ᵥ roots i) (hq : ∀ i, 0 ≤ ω ⬝ᵥ roots i)
    (hw : ∀ᶠ s in atTop, WeylProduct s (Fintype.card (ι s)) ω ρ roots)
    (hr : ∀ᶠ s in atTop, GradedReal S (A₀ s))
    (ha : ∃ T : ℝ, 0 < T ∧ ∀ᶠ s : ℕ in atTop, ∀ hs,
      (X s hs).M ≤ T*(s:ℝ)^2*Real.log (2*s)) :
    GradedHyp X :=
  h.graded hr ⟨_,weyl_dimension (D:=fun s => Fintype.card (ι s)) hp hq hw⟩ ha

end PowerFamily
end Kpz.ThermalCurrent
