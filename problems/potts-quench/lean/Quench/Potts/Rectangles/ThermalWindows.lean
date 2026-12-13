module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Convergence of thermal traces from convergence on disjoint windows

For varying finite spectra only positivity, convergence in each window
and a uniform estimate on the contribution outside a finite set are
needed. No ordering of the levels is required.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset
namespace Quench.Potts

variable {ι α : Type*} {f : Filter ι} [f.NeBot] {u : α → ℝ} {D : ι → ℝ} {v : ι → α → ℝ}

theorem sum_of_windows (hu : ∀ a, 0 ≤ u a)
    (hv : ∀ a, Tendsto (fun i => v i a) f (𝓝 (u a)))
    (hl : ∀ F : Finset α, ∀ᶠ i in f, ∑ a ∈ F, v i a ≤ D i)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ F : Finset α, ∀ᶠ i in f, D i ≤ ∑ a ∈ F, v i a + ε) :
    Summable u ∧ Tendsto D f (𝓝 (∑' a, u a)) := by
  have h (F : Finset α) : Tendsto (fun i => ∑ a ∈ F, v i a) f (𝓝 (∑ a ∈ F, u a)) :=
    tendsto_finsetSum F fun a _ => hv a
  obtain ⟨F,hF⟩ := ht 1 one_pos
  have hs : Summable u := by
    apply summable_of_sum_le (c := (∑ a ∈ F, u a)+1) hu
    intro G
    exact le_of_tendsto_of_tendsto (h G) ((h F).add_const _) ((hl G).and hF |>.mono
      fun _ hi => hi.1.trans hi.2)
  refine ⟨hs,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro x hx
    obtain ⟨G,hG⟩ := (hs.hasSum.eventually (lt_mem_nhds hx)).exists
    exact ((h G).eventually (lt_mem_nhds hG)).and (hl G) |>.mono fun _ hi => hi.1.trans_le hi.2
  intro x hx
  obtain ⟨ε,hε,he⟩ := exists_between (sub_pos.mpr hx)
  obtain ⟨G,hG⟩ := ht ε hε
  have h₀ : (∑ a ∈ G, u a)+ε < x := by
    rw [add_comm,← lt_sub_iff_add_lt]
    exact he.trans_le (sub_le_sub_left (hs.sum_le_tsum _ fun a _ => hu a) _)
  exact (hG.and (((h G).add_const ε).eventually (gt_mem_nhds h₀))).mono
    fun _ hi => hi.1.trans_lt hi.2

end Quench.Potts
end
