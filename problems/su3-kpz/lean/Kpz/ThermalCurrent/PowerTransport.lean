import Kpz.ThermalCurrent.CominusculeTransport
import Kpz.ThermalCurrent.VertexRayAutomatic
import Kpz.ThermalCurrent.VertexRayBond
import Kpz.ThermalCurrent.VertexRayDouble
import Kpz.YangianEnergy.OpenCut

/-!
# Classification and thermal transport on a cominuscule ray

The classification is for all invariant Hermitian interactions on a
fixed site. Its proof constructs a regular solution of the Yang–Baxter
equation and identifies the Hamiltonian by its finite list of energies.
The transport law applies independently of how the interaction was
obtained, and requires no choice of a scattering family.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.Yangian Kpz.ThermalTransport
open Filter Kpz.ThermalRegister Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {N d : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {L J : Type} [Fintype L] [Fintype J] {m : ℕ}
    {ω ρ : L → ℝ} {ν : Fin (m+1) → L → ℝ}
    {η : Bond d} {k : Two d} {σ : ℝ} {y v : Fin N → ℝ}

open Kpz.Yangian.Periodic

namespace GradedSite

/-- On a site with graded rows, one regular square gives the entire
family of invariant Hermitian solutions and decides transport on it. -/
theorem family [Nonempty J] {U : RootBasis V L J} (rows : GradedSite V)
    (h : RootFrame U ρ) (Q : RationalSquare V) (σ μ : ℝ) (hv : v ≠ 0) (β : ℝ) :
    ThreeHalves (openBond (Q.interaction_herm σ μ)) (V.act v) β ↔ σ ≠ 0 :=
  rows.transport_iff h rfl (Q.interaction_invariant σ μ) hv (Q.interaction_test σ μ v) hv β

end GradedSite

namespace PowerRay

variable {p : ℕ} {U : RootBasis V L J} (h : PowerRay U ω ρ p)
include h

theorem rows : GradedSite V := by
  intro hd k hh hi y σ hy hσ ht
  exact h.automatic (S:=ht.setting hd hh hi hy hσ) hy ht hσ

theorem transport_iff (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y)) (hv : v ≠ 0) (β : ℝ) :
    ThreeHalves η (V.act v) β ↔ σ ≠ 0 := by
  have : Nonempty J := ⟨h.long.choose⟩
  exact h.rows.transport_iff h.frame he hi hy ht hv β

theorem transport_of_open (he : η.h = toCfg k) (hn : ∀ z : ℂ, k ≠ z • 1)
    (hy : y ≠ 0) (hs : Small (Yangian.size V η (V.act y))) (hv : v ≠ 0) (β : ℝ) :
    ThreeHalves η (V.act v) β := by
  have : Nonempty J := ⟨h.long.choose⟩
  exact h.rows.transport_of_open h.frame he hn hy hs hv β

/-- The highest weight alone supplies both a classified family of
bonds and the transport law at every finite inverse temperature. -/
theorem classification :
    ∃ (I : Type) (_ : Fintype I) (Q : RationalSquare V)
      (D : Cominuscule Q.S.pair p p I L),
      (∀ i, D.m Q.root i = 0) ∧ Q.h8 = Q.S.bond D.chart.energy ∧
      (∀ (k : Two d) (σ : ℝ) (y : Fin N → ℝ), y ≠ 0 →
        ((Invariant V k ∧ kᴴ = k ∧ Test V k σ (V.act y)) ↔ ∃ μ, k = Q.interaction σ μ)) ∧
      (∀ (σ μ β : ℝ) (v : Fin N → ℝ), v ≠ 0 →
        (ThreeHalves (openBond (Q.interaction_herm σ μ)) (V.act v) β ↔ σ ≠ 0)) := by
  have : Nonempty J := ⟨h.long.choose⟩
  obtain ⟨I,inst,Q,D,hz,_,he⟩ := h.regular
  exact ⟨I,inst,Q,D,hz,he,fun _ _ _ hy => Q.classify hy,
    fun σ μ β _ hv => h.rows.family h.frame Q σ μ hv β⟩

end PowerRay

namespace RootFrame

variable {U : RootBasis V L J} (h : RootFrame U ρ)
    (hw : Casimir.FullRank U.rootWeight)
    (hg : ∀ j, ω ⬝ᵥ U.rootWeight j = 0 ∨ ω ⬝ᵥ U.rootWeight j = 1)
    (hl : ∃ j, ω ⬝ᵥ U.rootWeight j = 1 ∧ U.rootWeight j ⬝ᵥ U.rootWeight j = 2)
include h hw hg hl

theorem rows_of_signs (hs : SiteRay.CommonSigns U ω) : GradedSite V := by
  obtain ⟨μ,x,hx⟩ := h.highest
  obtain ⟨m,ν,ha⟩ := SiteRay.of_signs h hx hw hg hl hs
  exact ha.rows

theorem rows_of_two_levels {t : ℝ} (hn : ‖U.linearH ω - (t:ℂ) • 1‖ < 1) :
    GradedSite V := by
  obtain ⟨μ,x,hx⟩ := h.highest
  obtain ⟨m,ν,ha⟩ := SiteRay.of_two_levels h hx hw hg hl hn
  exact ha.rows

end RootFrame
end Kpz.ThermalCurrent
