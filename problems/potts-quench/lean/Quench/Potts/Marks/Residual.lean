module

public import Quench.Potts.Marks.Packing
public import Quench.Potts.Rectangles.ThermalWindows

/-!
# Convergence of traces with phases on moving windows

A uniform bound on the sum of absolute values gives absolute
summability in the limit. A vanishing residual outside finitely many
windows then allows the whole trace to pass to the limit, including
complex phases.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Filter Topology

variable {ι α : Type*} {X : ι → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {l : Filter ι} [l.NeBot] {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
  {s : ∀ i, α → Finset (X i)} {g : ∀ i, X i → E} {y : α → E}

theorem sum_of_phased_windows
    (disj : ∀ i, (Set.univ : Set α).PairwiseDisjoint (s i))
    (hv : ∀ p, Tendsto (fun i => ∑ x ∈ s i p, g i x) l (𝓝 (y p)))
    (hb : ∃ C : ℝ, ∀ᶠ i in l, ∑ x, ‖g i x‖ ≤ C)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ F : Finset α,
      ∀ᶠ i in l, ∑ x ∈ (F.biUnion (s i))ᶜ, ‖g i x‖ ≤ ε) :
    Summable y ∧ Tendsto (fun i => ∑ x, g i x) l (𝓝 (∑' p, y p)) := by
  have hd (i : ι) (G : Finset α) : (G:Set α).PairwiseDisjoint (s i) :=
    (disj i).subset (Set.subset_univ _)
  obtain ⟨C,hC⟩ := hb
  have hs : Summable y := by
    apply Summable.of_norm
    refine summable_of_sum_le (c := C) (fun _ => norm_nonneg _) fun G => ?_
    refine le_of_tendsto (tendsto_finsetSum G fun a _ => (hv a).norm) ?_
    filter_upwards [hC] with i hi
    refine le_trans (sum_le_sum fun a _ => norm_sum_le (s i a) (g i)) ?_
    rw [← sum_biUnion (hd i G)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => norm_nonneg _)).trans hi
  refine ⟨hs,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have h₀ : 0 < ε/3 := by positivity
  obtain ⟨F,hF⟩ := ht _ h₀
  obtain ⟨G,hG,hG'⟩ := ((eventually_ge_atTop F).and
    (Metric.tendsto_nhds.mp hs.hasSum _ h₀)).exists
  have hv' := tendsto_finsetSum G fun a _ => hv a
  filter_upwards [hF,Metric.tendsto_nhds.mp hv' _ h₀] with i hi hi'
  have h₁ : dist (∑ x, g i x) (∑ p ∈ G, ∑ x ∈ s i p, g i x) ≤ ε/3 := by
    rw [dist_eq_norm, ← sum_biUnion (hd i G),← sum_add_sum_compl (G.biUnion (s i)) (g i),
      add_sub_cancel_left]
    refine (norm_sum_le _ _).trans ((sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => norm_nonneg _)).trans hi)
    intro x hx
    apply mem_compl.mpr
    intro hx'
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp hx'
    exact mem_compl.mp hx (mem_biUnion.mpr ⟨p,hG hp,h⟩)
  refine (dist_triangle _ (∑ p ∈ G, y p) _).trans_lt
    ((add_le_add (dist_triangle _ (∑ p ∈ G, ∑ x ∈ s i p, g i x) _) le_rfl).trans_lt ?_)
  linarith

end Quench.Potts
