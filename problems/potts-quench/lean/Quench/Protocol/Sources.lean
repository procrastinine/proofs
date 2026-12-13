module

public import Quench.Protocol.Experiments

/-!
# Local uniformity in static fields

The common majorant also controls a change of source. In particular
the partition ratios vary locally uniformly in all static strengths,
including complex strengths before taking a logarithm.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {ι α X : Type*} {l : Filter ι} {W V : ι → Marks α} {U T : Majorant}

structure RegularSources [TopologicalSpace X] (c : X → Profile α) : Prop where
  local_bound : ∀ x, ∃ R, ∀ᶠ y in 𝓝 x, BoundedField (c y) R
  continuous : ∀ t a, Continuous (fun y => c y t a)

theorem RegularSources.at_point [TopologicalSpace X] {c : X → Profile α}
    (hc : RegularSources c) (x : X) : ∃ R, BoundedField (c x) R := by
  obtain ⟨R,hR⟩ := hc.local_bound x
  exact ⟨R,hR.self_of_nhds⟩

variable [Fintype α]

def staticSource (h : α → ℂ) : Profile α := fun _ => h

theorem regular_static : RegularSources (staticSource (α := α)) where
  local_bound x := by
    refine ⟨‖x‖+1,?_⟩
    have hh : ∀ᶠ y in 𝓝 x, ‖y‖ < ‖x‖+1 :=
      (continuous_norm.tendsto x).eventually_lt_const (by linarith)
    have hp : 0 ≤ ‖x‖+1 := by positivity
    exact hh.mono fun y hy => ⟨hp,fun _ => measurable_const,fun _ a =>
      (pi_norm_le_iff_of_nonneg hp).mp hy.le a⟩
  continuous _ a := continuous_apply a

variable [TopologicalSpace X] [FirstCountableTopology X] {c : X → Profile α}

theorem Dominated.source_stable (hw : Dominated W U) (hc : RegularSources c) :
    Stable l (fun i y => partition (W i) (c y)) := by
  classical
  intro x ε hε
  obtain ⟨R,hR⟩ := hc.local_bound x
  have hx := hR.self_of_nhds
  let G := fun y => if BoundedField (c y) R then insertions (c y) else insertions (c x)
  have hg : ∀ y, Controlled (G y) R := by
    intro y
    unfold G
    split
    · rename_i h
      exact h.controlled
    exact hx.controlled
  have ht : ∀ n a z, Ordered z →
      Tendsto (fun y => G y n a z) (𝓝 x) (𝓝 (insertions (c x) n a z)) := by
    intro n a z _
    have hh : Continuous (fun y => insertions (c y) n a z) := by
      unfold insertions
      exact continuous_finsetProd _ fun j _ => hc.continuous _ _
    exact (hh.tendsto x).congr' (hR.mono fun y hy => by simp [G,hy])
  obtain ⟨A,hA,B,hB,hb⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp
    (hw.test_pairing hx.controlled hg ht) ε hε)
  refine ⟨{y | B y ∧ BoundedField (c y) R},hB.and hR,?_⟩
  refine .of_forall fun i y hy => ?_
  have hh := hb (eventually_top.mp hA i) hy.1
  simpa [partition,G,hy.2] using hh.le

variable [l.IsCountablyGenerated]

theorem Words.sources (hd : Words l (fun i => W i - V i)) (hw : Dominated W U)
    (hv : Dominated V T) (hc : RegularSources c) :
    TendstoLocallyUniformly
      (fun i y => Quench.Protocol.partition (W i) (c y) - Quench.Protocol.partition (V i) (c y))
      (fun _ => 0) l := by
  apply ((hw.source_stable hc).sub (hv.source_stable hc)).uniform
  intro x
  obtain ⟨R,hR⟩ := hc.at_point x
  exact hd.difference hw hv hR

theorem WordLimits.sources [l.NeBot] (hd : WordLimits l W) (hw : Dominated W U)
    (hc : RegularSources c) :
    ∃ f, Continuous f ∧ TendstoLocallyUniformly
      (fun i y => Quench.Protocol.partition (W i) (c y)) f l := by
  apply (hw.source_stable hc).limits
  intro x
  obtain ⟨R,hR⟩ := hc.at_point x
  exact hd.partition hw hR

end Quench.Protocol
end
