module

public import Quench.FK.Cut
public import Quench.FK.Order

/-!
# Enlarging a domain and extending a connection by one edge

Adding bonds increases every pair probability. Positive association
also bounds from below the cost of moving one endpoint by an included
edge, uniformly in the remaining geometry.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK.Model

variable {V E : Type*} [Finite V] [DecidableEq E]
  (P : Model V E) (r : Setoid V) {S T : Finset E}

theorem prob_subset (h : S ⊆ T) (x : V × V) : P.prob r S x ≤ P.prob r T x := by
  have he : S ∪ (T \ S) = T := union_sdiff_of_subset h
  have hd : Disjoint S (T \ S) :=
    Finset.disjoint_left.mpr (fun _ hs ht => (mem_sdiff.mp ht).2 hs)
  conv_rhs => rw [← he, P.prob_cut r hd]
  conv_lhs => rw [← P.mean_const r (S ∪ (T \ S)) (P.prob r S x)]
  exact P.mean_mono _ _ fun _ _ => (P.same).probability S le_sup_left x

omit [DecidableEq E] in
theorem prob_chain (T : Finset E) (x y z : V) :
    P.prob r T (x,y) * P.prob r T (y,z) ≤ P.prob r T (x,z) := by
  unfold prob
  refine (P.association T r (P.connect_mono r (x,y)) (P.connect_mono r (y,z))).trans ?_
  refine P.mean_mono _ _ fun ω _ => ?_
  let s := r ⊔ links P.ends ω
  by_cases h : s x y ∧ s y z
  · change linked s (x,y) * linked s (y,z) ≤ linked s (x,z)
    simp [linked,h.1,h.2,s.trans' h.1 h.2]
  refine le_trans ?_ (linked_mem s (x,z)).1
  change linked s (x,y) * linked s (y,z) ≤ _
  rcases not_and_or.mp h with h|h <;> simp [linked,h]

theorem prob_edge {e : E} (he : e ∈ T) :
    P.odds e / (P.q + P.odds e) ≤ P.prob r T (P.ends e) := by
  have h := P.retained_connection r (T.erase e) e (notMem_erase _ _)
  rw [insert_erase he] at h
  rw [h]
  exact (P.chance_bound r _ _).1.trans (le_add_of_nonneg_left
    (mul_nonneg (sub_nonneg.mpr (P.chance_mem r _ _).2.le) (P.prob_mem _ _ _).1))

theorem prob_extend {e : E} (he : e ∈ T) (x : V) :
    P.prob r T (x,(P.ends e).1) * (P.odds e / (P.q + P.odds e)) ≤
      P.prob r T (x,(P.ends e).2) :=
  (mul_le_mul_of_nonneg_left (P.prob_edge r he) (P.prob_mem r _ _).1).trans
    (P.prob_chain r T x _ _)

end Quench.FK.Model
