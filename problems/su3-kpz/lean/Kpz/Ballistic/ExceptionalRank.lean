import Kpz.Ballistic.PeakRecords
import Kpz.Ballistic.LadderTest
import Kpz.Ballistic.GradedRank
import Kpz.ThermalRegister.TestSite

/-!
# A ballistic direction for the two exceptional short roots

The ladders constructed from the two short-root tables have all the
inputs to the concentration argument. A single finite register in
the selected sequence detects a nonzero current weight.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalOrder Kpz.ThermalCurrent.Reduction

variable {N d m : ℕ} {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {D : Rep 𝔤 (Fin m)} {p q : Fin N → ℝ}

namespace Drude

variable [NeZero d] {η : Bond d} {β : ℝ} {k : Two d} {σ : ℝ} {y : Fin N → ℝ}
open Gaps Kpz.ThermalCurrent.ShortRoot Kpz.Yangian.RootConstruction
variable {h : ℝ} {L J : Type} [Fintype L] [Fintype J] {U : RootBasis V L J}
    {ρ θ ν τ : L → ℝ} {C₀ : Kpz.ThermalCurrent.ShortRoot.Chain U ρ θ ν τ h}

theorem exceptional_charged (T : Ladder V h) (hT : C₀.Generated T.toTower)
    (Q : RationalSquare V) (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y)) (hσ : σ ≠ 0)
    (hp : p ≠ 0) (β : ℝ) :
    ∃ w ∈ center 𝔤 p, 0 < p ⬝ᵥ w ∧ 0 < spin (act_admissible he hi p) β V w := by
  obtain ⟨w,hw,hw',φ,hφ,hc,hm⟩ := ladder_limit T hp hT
  obtain ⟨hv,htest⟩ := own_response (allLevels T) he hi hy ht hσ T.positive.ne' hw hw'
    (full_dim T hT) hc hφ hm β
  obtain ⟨i,hi'⟩ := htest.exists
  exact ⟨w,hw,hw',LadderGate.ballistic (T.register (φ i)) Q he hi hy ht hσ T.positive
    (mem_centralizer.mp (center_le 𝔤 p hw)) hv (allLevels T (φ i)) rfl hi'⟩

theorem normalized_charged (rows : GradedSite V ∨ ShortSite V)
    (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y)) (hσ : σ ≠ 0)
    (hV : V.cT ≠ 0) (hp : p ≠ 0) (β : ℝ) :
    ∃ w ∈ center 𝔤 p, 0 < p ⬝ᵥ w ∧ 0 < spin (act_admissible he hi p) β V w := by
  rcases rows with g|g
  · exact graded_charged g he hi hy ht hσ hV hp β
  obtain ⟨Q⟩ := g.rational
  have hn : V.act p ≠ 0 := mt (act_injective hV) hp
  have hd := Kpz.Experiment.two_le_of_traceless hn (V.trace_act p)
  let S := ht.setting hd (bond_herm he) hi hy hσ
  obtain ⟨_,J,_,R,ρ,x,fr,h⟩ := g
  rcases h with ⟨e,hu,hx⟩|⟨e,hu,hx⟩
  · obtain ⟨_,_,C,T,hT⟩ := g2_ladder (S:=S) fr e hu hx
    exact exceptional_charged T hT Q he hi hy ht hσ hp β
  obtain ⟨_,_,C,T,hT⟩ := f4_ladder (S:=S) fr e hu hx
  exact exceptional_charged T hT Q he hi hy ht hσ hp β

end Drude

end Kpz.Ballistic
