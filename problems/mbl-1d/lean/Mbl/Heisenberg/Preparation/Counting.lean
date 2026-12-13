module

public import Mbl.Heisenberg.Preparation.Cost

/-!
# Few translates of any sample can fail without classical crowding
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

open Spectral Metric Filter
open scoped Topology

namespace CoreProblem

open Matrix hiding zpow_neg zpow_mul

variable {u : ℝ} {r : ℕ} {I M J : Finset ℤ} {x v : Sample}
    (P : CoreProblem u I M J) (h : Size u r J)

abbrev Node (u : ℝ) (r : ℕ) := Fin (trials u r)

lemma translate (u : ℝ) (ω v : Sample) (t a : ℝ) :
    line u (line u ω v a) v (t-a) = line u ω v t := by
  rw [line,line,line,shiftBy,shiftBy,shiftBy,add_assoc,← add_smul,← mul_add,add_sub_cancel]

include h

lemma few_small (hx : x ∈ P.active) (hv : Direction u I J v)
    (g : Groups u r I x) (p : Cluster.Row I) (a : Node u r)
    (S : Finset (Node u r))
    (hs : ∀ j ∈ S, ‖P.profile r x v (g.pair p) (line u x v (grid j-grid a))‖ ≤
      u^(-(corePower r:ℤ))) : (S.card:ℝ) ≤ u := by
  obtain ⟨F,hF,hb,he⟩ := P.analytic_profile h hx hv.1 (g.gap p)
  obtain ⟨t,ht,hl⟩ := P.profile_lower h hx hv (g.gap p)
  rw [← he t ht] at hl
  have hR : 2 ≤ u^(32:ℤ) := (show 2 ≤ u by linarith [h.big]).trans
    ((zpow_one u).ge.trans (h.zle (by decide)))
  have hL : 1 ≤ (trials u r:ℝ) := by exact_mod_cast (trials_pos h)
  have hsub : closedBall (0:ℂ) (u^(32:ℤ)) ⊆ ball 0 (u^(40:ℤ)) :=
    closedBall_subset_ball (h.zlt (by decide))
  let z := fun j : Node u r => ((grid j-grid a:ℝ):ℂ)
  apply le_trans _ (order_le h (g.pair_size p))
  refine Nat.cast_le.mpr (le_of_lt (sparse (S := S) (z := z) hR hL ?_ ?_
    (hF.mono hsub) (fun z hz => hb z (hsub hz)) (h.zpos _).le ?_ ?_
    ((P.cost h (g.pair_size p)).trans_le hl)))
  · intro j _
    rw [show z j = ((grid j-grid a:ℝ):ℂ) from rfl,complex_norm_real]
    exact grid_sub _ _
  · intro i _ j _ hij
    unfold z
    rw [← Complex.ofReal_sub,complex_norm_real,sub_sub_sub_cancel_right]
    exact grid_gap hij
  · intro j hj
    unfold z
    rw [he _ (grid_sub _ _)]
    exact hs j hj
  · rwa [complex_norm_real]

lemma count_failed (ω : Sample) (hv : Direction u I J v) (S : Finset (Node u r))
    (hs : ∀ j ∈ S, line u ω v (grid j) ∈ P.active ∧ ¬ P.Good r v (line u ω v (grid j)) ∧
      line u ω v (grid j) ∉ Cluster.crowded I r (u^(-300:ℤ))) :
    (S.card:ℝ) ≤ u^(3:ℤ) := by
  rcases S.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · simpa using (h.zpos 3).le
  let x := line u ω v (grid a)
  have hx : x ∈ P.active := (hs a ha).1
  obtain ⟨g⟩ := P.groups h (hs a ha).2.2
  let bad := fun (p : Cluster.Row I) (j : Node u r) =>
    ‖P.profile r x v (g.pair p) (line u x v (grid j-grid a))‖ ≤ u^(-(corePower r:ℤ))
  have hh : (S.card:ℝ) ≤ dim (Cluster.Row I) * u := by
    refine count_union S bad ?_ (fun p T _ => P.few_small h hx hv g p a T)
    intro j hj
    apply P.profile_upper h hx hv.1 g (grid_sub j a)
    unfold x
    rw [translate]
    exact (hs _ hj).2.1
  have hc := (h.dim_le P.left_subset).trans_eq (zpow_one u).symm
  rw [dim,Fintype.card_prod,Nat.cast_mul] at hh
  exact hh.trans (h.mult h.pos.le (h.mult (by positivity) hc hc
    (by decide : (1:ℤ)+1 ≤ 2)) (zpow_one u).ge (by decide))

end CoreProblem

end Rotation

end Mbl.Heisenberg
