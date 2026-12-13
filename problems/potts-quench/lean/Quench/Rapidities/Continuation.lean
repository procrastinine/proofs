module

public import Quench.Rapidities.Implicit
public import Mathlib.Topology.Connected.Clopen

/-!
# Uniqueness propagates on the entire angle and twist rectangle
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

variable {p : ℝ × ℝ}

theorem unique_open (d : DressingFamily) (hp : p ∈ region)
    (h : ∃! u : Fin n → ℝ, Good p u) :
    ∀ᶠ q in 𝓝[region] p, ∃! u : Fin n → ℝ, Good q u := by
  obtain ⟨u,hu,h₀⟩ := h
  obtain ⟨V,_,_,hV,h₁⟩ := hu.implicit hp (d _ hp.1.1 hp.1.2)
  refine eventually_of_ultra fun v hv => ?_
  have ht : Tendsto id v (𝓝 p) := hv.trans nhdsWithin_le_nhds
  have hr : ∀ᶠ q in v, q ∈ region := hv self_mem_nhdsWithin
  suffices he : ∀ᶠ q in v, ∀ u : Fin n → ℝ, Good q u → V q = u by
    filter_upwards [hV.filter_mono hv,he] with q hq hq'
    exact ⟨V q,hq,fun t h => (hq' t h).symm⟩
  by_contra hn
  have he := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
  push Not at he
  let U (q : ℝ × ℝ) := Classical.epsilon fun t : Fin n → ℝ => Good q t ∧ V q ≠ t
  have hU : ∀ᶠ q in v, Good q (U q) ∧ V q ≠ U q :=
    he.mono fun _ hi => Classical.epsilon_spec hi
  obtain ⟨w,hw,hw'⟩ := Good.compact d (U := U) hp ht hr (hU.mono fun _ hi => hi.1)
  rw [h₀ _ hw] at hw'
  obtain ⟨q,hq,hq'⟩ := (hU.and ((ht.prodMk_nhds hw').eventually h₁)).exists
  exact hq.2 (hq' hq.1)

theorem unique_closed (d : DressingFamily) (hp : p ∈ region)
    (h : ¬ ∃! u : Fin n → ℝ, Good p u) :
    ∀ᶠ q in 𝓝[region] p, ¬ ∃! u : Fin n → ℝ, Good q u := by
  refine eventually_of_ultra fun v hv => ?_
  by_contra hn
  have he := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
  simp only [not_not] at he
  have ht : Tendsto id v (𝓝 p) := hv.trans nhdsWithin_le_nhds
  have hr : ∀ᶠ q in v, q ∈ region := hv self_mem_nhdsWithin
  obtain ⟨u,hu,hu'⟩ := Good.compact d (U := roots n) hp ht hr (he.mono fun _ hi => roots_eq hi)
  refine h ⟨u,hu,fun w hw => ?_⟩
  obtain ⟨V,hV,h₀,h₁,_⟩ := hw.implicit hp (d _ hp.1.1 hp.1.2)
  have hv' : Tendsto V v (𝓝 w) := by
    rw [← h₀]
    exact hV.continuousAt.tendsto.mono_left (hv.trans nhdsWithin_le_nhds)
  refine tendsto_nhds_unique_of_eventuallyEq hv' hu' ?_
  filter_upwards [h₁.filter_mono hv,he] with q hq hq'
  exact hq'.unique hq (roots_eq hq')

theorem unique_propagates (d : DressingFamily)
    (h : ∃ p ∈ region, ∃! u : Fin n → ℝ, Good p u) :
    ∀ p ∈ region, ∃! u : Fin n → ℝ, Good p u := by
  let S := {q : region | ∃! u : Fin n → ℝ, Good q.val u}
  have ht (q : region) : Tendsto (fun r : region => r.val) (𝓝 q) (𝓝[region] q.val) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
      .of_forall (fun r => r.property)⟩
  have hc : IsClopen S := by
    constructor
    · rw [← isOpen_compl_iff]
      exact isOpen_iff_mem_nhds.mpr fun q hq =>
        (ht q).eventually (unique_closed d q.property hq)
    · exact isOpen_iff_mem_nhds.mpr fun q hq =>
        (ht q).eventually (unique_open d q.property hq)
  have hp : IsPreconnected region := isPreconnected_Icc.prod isPreconnected_Ioo
  let : PreconnectedSpace region := isPreconnected_iff_preconnectedSpace.mp hp
  obtain ⟨p,hp,hu⟩ := h
  have he := hc.eq_univ ⟨⟨p,hp⟩,hu⟩
  intro q hq
  exact show (⟨q,hq⟩ : region) ∈ S by rw [he];exact Set.mem_univ _

end Quench.Bethe
end
