module

public import Quench.Pairings.Graph

/-!
# Returning every reachable state to the short reference matching
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Bethe.Pairings

open Four
open scoped Classical

variable {n m : ℕ}

@[simp] theorem prev_second (j : Fin n) : prev (site j true) = site j false :=
  (finRotate _).symm_apply_eq.mpr (next_first j).symm

variable [NeZero n]

@[simp] theorem zero_ne_second (j : Fin n) : (0:Fin (2*n)) ≠ site j true := by
  intro h
  have he := congrArg Fin.val h
  simp [site] at he

theorem canon_idem (p : State n) :
    canon (canon p.1 p.2).1 (canon p.1 p.2).2 = canon p.1 p.2 := by
  by_cases h : p.1 = short n ∧ p.2.val % 2 = 0
  · rw [show canon p.1 p.2 = origin n from ite_eq_left h]
    simp [origin,canon]
  rw [show canon p.1 p.2 = p from ite_eq_right h]
  exact ite_eq_right h

theorem canon_live (p : Live n) : canon p.val.1 p.val.2 = p.val := by
  induction p using live_induction with
  | h₀ => simp [origin,canon]
  | h p hp i => exact canon_idem (join p.val.1 i,nextCut p.val.1 p.val.2 i)

/-- The pair at site `j` is already short and the marked cut misses its interior. -/
def Complete (p : State n) (j : Fin n) :=
  p.1.pair (site j false) = site j true ∧ p.2 ≠ site j true

private theorem marked {A : Matching n} {k : Fin (2*n)} {j : Fin n}
    (hk : k ≠ site j true) : (canon A k).2 ≠ site j true := by
  unfold canon
  split
  · exact zero_ne_second j
  exact hk

omit [NeZero n] in
private theorem after_ne {k : Fin (2*n)} {j : Fin n} (h : k ≠ site j false) :
    finRotate (2*n) k ≠ site j true := by
  rw [← next_first]
  exact (finRotate _).injective.ne h

theorem complete_step (p : State n) (j : Fin n) : Complete (step p (site j true)) j := by
  constructor
  · rw [step_fst]
    simpa only [prev_second] using join_left p.1 (site j true)
  apply marked
  rw [nextCut,prev_second]
  split_ifs with hk h
  · exact after_ne (by simp)
  · exact after_ne h
  exact hk

theorem complete_preserved {p : State n} {j : Fin n} (h : Complete p j) (i : Fin n) :
    Complete (step p (site i true)) j := by
  by_cases hi : i=j
  · exact hi.symm ▸ complete_step p j
  have hA := h.1
  have ht : site j false ≠ p.1.pair (site i true) := by
    rw [Ne,← p.1.pair_eq,hA]
    simp [Ne.symm hi]
  have hf : site j false ≠ p.1.pair (site i false) := by
    rw [Ne,← p.1.pair_eq,hA]
    simp
  constructor
  · rw [step_fst,join_other p.1 (site i true) (by simp [Ne.symm hi]) (by simp)
      (by rwa [prev_second]) ht,hA]
  apply marked
  rw [nextCut]
  split_ifs
  · exact after_ne (by simp)
  · exact after_ne ht.symm
  exact h.2

theorem complete_root (p : Live n) (h : ∀ j, Complete p.val j) : p = root n := by
  have hs : p.val.1 = short n := by
    apply Matching.ext
    funext k
    apply sites_cases _ k
    intro j b
    cases b
    · exact (h j).1.trans (short_first _).symm
    rw [short_second,Matching.pair_eq]
    exact (h j).1.symm
  have hk : p.val.2.val % 2 = 0 := by
    obtain ⟨⟨i,b⟩,he⟩ := (sites n).surjective p.val.2
    cases b
    · rw [← he,sites_apply]
      simp [site]
    exact absurd he.symm (h i).2
  apply Subtype.ext
  calc
    _ = canon p.val.1 p.val.2 := (canon_live p).symm
    _ = origin n := ite_eq_left ⟨hs,hk⟩

/-- Any property preserved under every step holds at the root if it holds anywhere. -/
theorem reset (P : Live n → Prop) (h : ∀ p, P p → ∀ i, P (move p i))
    (p : Live n) (hp : P p) : P (root n) := by
  have hs (S : Finset (Fin n)) : ∃ q : Live n, P q ∧ ∀ j ∈ S, Complete q.val j := by
    induction S using Finset.induction_on with
    | empty => exact ⟨p,hp,by simp⟩
    | @insert i S _ ih =>
      obtain ⟨q,hq,hs⟩ := ih
      refine ⟨move q (site i true),h q hq _,fun j hj => ?_⟩
      rcases mem_insert.mp hj with he|he
      · subst j
        exact complete_step _ _
      exact complete_preserved (hs j he) _
  obtain ⟨q,hq,hc⟩ := hs univ
  exact complete_root q (fun j => hc j (mem_univ _)) ▸ hq

/-- The forward graph is strongly connected. No positive lower bound on a
step weight is needed beyond strict positivity at that edge. -/
theorem linked {A : Matrix (Live n) (Live n) ℝ} (ha : ∀ p i, 0 < A p (move p i)) :
    Perron.Linked A := by
  intro P hp p hq
  have h : ∀ p, P p → ∀ i, P (move p i) := fun p h i => hp p _ h (ha _ _)
  exact live_induction P (reset P h p hq) h

end Quench.Bethe.Pairings
end
