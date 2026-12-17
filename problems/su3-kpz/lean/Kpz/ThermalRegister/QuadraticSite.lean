import Kpz.ThermalRegister.HierarchyResponse
import Kpz.ThermalRegister.CellResponses
import Kpz.ThermalRegister.CurrentResponses
import Kpz.ThermalCurrent.VertexQuadraticFamily
import Kpz.ThermalCurrent.VertexRayExceptional

/-!
# Lower transport estimates on the two exceptional short-root sites

A quadratic auxiliary row has a reducible spin space. Its successive
irreducible levels have nondecreasing dimensions. This follows from
commutation of adjacent transitions and irreducibility on each level.
-/

noncomputable section

open Matrix Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy Kpz.Yangian
open Kpz.ThermalRegister.Response
open scoped Topology

namespace Kpz.ThermalCurrent

open Quadratic ShortRoot

variable {N d m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {S : Kpz.LaxFamily.Setting N d}
    {L J : Type} [Fintype L] [Fintype J]
    {U : RootBasis S.V L J} {ρ : L → ℝ} {x : Matrix (Fin d) Unit ℂ}

/-- A site admitting a quadratic auxiliary ladder. -/
def QuadraticSite (V : Rep G (Fin d)) : Prop :=
  ∃ h : ℝ, Nonempty (Ladder V h)

theorem ShortRoot.g2_site (H : RootFrame U ρ) (e : Fin 6 ≃ J)
    (hu : G2Table.data.Realized U e) (hx : U.HighestColumn (U.rootWeight (e 3)) x) :
    QuadraticSite S.V := by
  obtain ⟨_,_,_,T,_⟩ := g2_ladder H e hu hx
  exact ⟨4,⟨T⟩⟩

theorem ShortRoot.f4_site (H : RootFrame U ρ) (e : Fin 24 ≃ J)
    (hu : F4Table.data.Realized U e) (hx : U.HighestColumn (U.rootWeight (e 0)) x) :
    QuadraticSite S.V := by
  obtain ⟨_,_,_,T,_⟩ := f4_ladder H e hu hx
  exact ⟨9,⟨T⟩⟩

variable [NeZero d] {η : Bond d} {h : Two d} {y v : Fin N → ℝ} {σ : ℝ}

theorem QuadraticSite.hierarchy (hs : QuadraticSite V) (Q : RationalSquare V) :
    Q.HierarchyResponses := by
  obtain ⟨_,⟨T⟩⟩ := hs
  intro c m _ hc v hv β
  exact Cell.ladder_responses Q hc _ T T.positive hv

theorem QuadraticSite.responses (hs : QuadraticSite V) (Q : RationalSquare V)
    (he : η.h = toCfg h) (hi : Invariant V h) (hy : y ≠ 0) (hσ : σ ≠ 0)
    (ht : Test V h σ (V.act y)) (hv : V.act v ≠ 0) (β : ℝ) :
    (GibbsLimit.canonical η β).PhysicalResponses (V.act v) (weight η (V.act v) σ β) := by
  obtain ⟨_,⟨T⟩⟩ := hs
  exact ladder_responses _ T T.positive Q he hi hy hσ ht hv

/-- The normalization uses the physical current and susceptibility of
the open-chain Gibbs states. No upper packet estimate is needed. -/
theorem Passes.recurrent {q : One d} (h : Passes η q σ) (β : ℝ)
    (hr : (GibbsLimit.canonical η β).PhysicalResponses q (weight η q σ β)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ T : ℝ, 1 ≤ T →
      ∃ t : ℝ, T ≤ t ∧ t ≤ b*T^3 ∧ a*t^((4:ℝ)/3) ≤ physicalMoment η β q 2 t := by
  have hw := (h.overlap β).1
  obtain ⟨_,hn,n,G,V,H,v,he,hi,rfl,_⟩ := h
  have hz := right_ne_zero_of_mul (ne_of_gt hw)
  have hc := invariant_conserves he hi v
  have hp := (GibbsLimit.canonical η β).susceptibility_positive _ (V.trace_act v) hn
  let A := thermalCharge η β (V.act v) hc (V.trace_act v) hn
  have hs := (hr.responses hc hp).overlap (Complex.ofReal_ne_zero.mpr hz)
  simp_rw [physicalMoment_eq he hi hn]
  exact A.recurrent_spreading (hs.scales A.weak)

theorem QuadraticSite.spreading (hs : QuadraticSite V) (Q : RationalSquare V)
    (he : η.h = toCfg h) (hi : Invariant V h) (hy : y ≠ 0) (hσ : σ ≠ 0)
    (ht : Test V h σ (V.act y)) (hv : V.act v ≠ 0) (β : ℝ) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ T : ℝ, 1 ≤ T →
      ∃ t : ℝ, T ≤ t ∧ t ≤ b*T^3 ∧ a*t^((4:ℝ)/3) ≤ physicalMoment η β (V.act v) 2 t) ∧
    ((GibbsLimit.canonical η β).PhysicalPackets (V.act v) → ThreeHalves η (V.act v) β) := by
  have hr := hs.responses Q he hi hy hσ ht hv β
  have hp := passes_of_direction he hi hy ht hσ hv
  exact ⟨hp.recurrent β hr,fun hu => hp.transport hu hr⟩

end Kpz.ThermalCurrent
