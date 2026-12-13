module

public import Quench.FK.Readout

/-!
# A common finite-volume estimate for every local event

Conditioning on the exterior modifies only the partition on the
boundary. An ordered comparison with the fully wired law then
bounds the response of edge and connectivity events by a sum of
one-arm probabilities.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK.Model

variable {V E I : Type*} [DecidableEq E] (P : Model V E) {A T : Finset E}
  {r s : Setoid V} {x : V}
variable {U : Finset V} {o : V} [Finite V]

theorem outcome_reach (ho : o ∈ U) (hr : r ≤ fuse U) {τ : Test V E} (ha : active A τ) :
    P.mean (fuse U) A (P.outcome (fuse U) τ) - P.mean r A (P.outcome r τ) ≤
      P.prob (fuse U) A ((P.endpoint τ).1,o) := by
  have h (a : V × V) := P.explore (fuse_root ho hr) A a
  rcases τ with e|a
  · refine (le_abs_self _).trans ((P.edge_difference _ _ (show e ∈ A from ha)).trans ?_)
    rw [abs_of_nonneg (sub_nonneg.mpr (P.same.probability _ hr _))]
    exact h (P.ends e)
  exact h a

variable [Fintype I] {Q : I → Test V E} {F : (I → ℝ) → ℝ}

theorem inspect_wired (ho : o ∈ U) (hr : r ≤ fuse U) (ha : ∀ i, active A (Q i))
    (hF : ∀ z, F z ∈ Set.Icc (0:ℝ) 1) :
    |P.inspect Q F (fuse U) A - P.inspect Q F r A| ≤
      ∑ i, P.prob (fuse U) A ((P.endpoint (Q i)).1,o) :=
  (P.inspect_diff Q F hF hr A).trans (sum_le_sum fun i _ => P.outcome_reach ho hr (ha i))

namespace Region

variable {P : Model V E} (h : Region P A T U)
include h

omit [Finite V] in
theorem record_le (hs : s ≤ fuse U) (ω : Finset E) : P.record s (T \ A) ω ≤ fuse U := by
  refine sup_le hs (links_le.mpr fun e he => ?_)
  have hx := mem_sdiff.mp (mem_inter.mp he).2
  have hh := h.omitted e hx.1 hx.2
  exact fuse_pair hh.1 hh.2

omit [Finite V] [Fintype I] in
theorem inspect_record (ha : ∀ i, active A (Q i)) (s : Setoid V) (F : (I → ℝ) → ℝ) :
    P.inspect Q F s T =
      P.mean s T (fun ω => P.inspect Q F (P.record s (T \ A) ω) A) := by
  have he : A ∪ (T \ A) = T := union_sdiff_of_subset h.subset
  have hd : Disjoint A (T \ A) := disjoint_sdiff_self_right
  conv_lhs => rw [inspect,← he,P.conditional _ hd,he]
  refine P.mean_congr _ _ fun ξ _ => P.mean_congr _ _ fun ω _ => ?_
  exact congrArg F (funext fun i => P.outcome_cut hd (ha i) s ω ξ)

theorem inspect_bound (ho : o ∈ U) (hr : r ≤ fuse U) (hs : s ≤ fuse U)
    (ha : ∀ i, active A (Q i)) (hF : ∀ z, F z ∈ Set.Icc (0:ℝ) 1) :
    |P.inspect Q F r A - P.inspect Q F s T| ≤
      2 * ∑ i, P.prob (fuse U) T ((P.endpoint (Q i)).1,o) := by
  have h₁ (t : Setoid V) (ht : t ≤ fuse U) :
      |P.inspect Q F r A - P.inspect Q F t A| ≤
        2 * ∑ i, P.prob (fuse U) T ((P.endpoint (Q i)).1,o) := by
    simp_rw [h.restrict,two_mul]
    refine (abs_sub_le _ (P.inspect Q F (fuse U) A) _).trans ?_
    rw [abs_sub_comm (P.inspect Q F r A)]
    exact add_le_add (P.inspect_wired ho hr ha hF) (P.inspect_wired ho ht ha hF)
  rw [h.inspect_record ha,← P.mean_const s T (P.inspect Q F r A),← P.mean_sub]
  exact P.mean_abs _ _ fun ω _ => h₁ _ (h.record_le hs ω)

end Region

end Quench.FK.Model
