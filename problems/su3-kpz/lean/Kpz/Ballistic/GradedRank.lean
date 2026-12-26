import Kpz.Ballistic.RankLower
import Kpz.ThermalCurrent.GradedSite

/-!
# Ballistic rank from the graded families

For a site admitting graded rows the auxiliary hypotheses follow
from the same family used for the zero-field transport theorem.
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

lemma bond_herm (he : η.h = toCfg k) : kᴴ = k := by
  apply (Matrix.reindexAlgEquiv ℂ ℂ (cfgEquiv d)).injective
  change toCfg kᴴ = toCfg k
  rw [← toCfg_conjTranspose,← he,η.herm]

theorem graded_charged (rows : GradedSite V)
    (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y)) (hσ : σ ≠ 0)
    (hV : V.cT ≠ 0) (hp : p ≠ 0) (β : ℝ) :
    ∃ w ∈ center 𝔤 p, 0 < p ⬝ᵥ w ∧ 0 < spin (act_admissible he hi p) β V w := by
  have hn : V.act p ≠ 0 := mt (act_injective hV) hp
  have hd := Kpz.Experiment.two_le_of_traceless hn (V.trace_act p)
  obtain ⟨n,_,A,X,hg⟩ := rows hd k (bond_herm he) hi y σ hy hσ ht
  refine Gaps.charged A he hi hy ht hσ hV hp hg.growth ?_ ?_ β
  · simpa only [Fintype.card_fin] using hg.dimension
  filter_upwards [eventually_ge_atTop 1] with s hs
  exact ⟨_,_,_,_,_,(X s hs).labels⟩

theorem graded_rank (rows : GradedSite V)
    (he : η.h = toCfg k) (hi : Invariant V k)
    (hy : y ≠ 0) (ht : Test V k σ (V.act y)) (hσ : σ ≠ 0)
    (hV : V.cT ≠ 0) (hp : p ≠ 0) (β : ℝ) :
    1 ≤ rank (spin (act_admissible he hi p) β V) ∧
      rank (spin (act_admissible he hi p) β V) ≤ Module.finrank ℝ (center 𝔤 p) := by
  obtain ⟨_,_,_,hw⟩ := graded_charged rows he hi hy ht hσ hV hp β
  exact ⟨rank_pos _ hw,rank_upper he hi hy ht p β⟩

end Drude

end Kpz.Ballistic
