module

public import Quench.FK.Exploration

/-!
# Covariance of two connectivity tests

A merger changes the law by a known density. Combining it with the
one-component exploration bounds the covariance by probabilities of
connections from one test to the other in the original law. For cluster
weight at least two there is no extra prefactor.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

variable {V E : Type*}

/-- If a was already connected the density is q, but reaching its first
end then also reaches its second end. Otherwise the density is one. -/
theorem merge_reach (r : Setoid V) (a : V × V) (x : V) {q : ℝ} (hq : 2 ≤ q) :
    (1 + (q-1) * linked r a) * linked (r ⊔ wire a) (x,a.1) ≤
      (q-1) * (linked r (x,a.1) + linked r (x,a.2)) := by
  have he : (r ⊔ wire a) x a.1 ↔ r x a.1 ∨ r x a.2 := by
    rw [after_wire r a (x,a.1)]
    simp
    tauto
  by_cases ha : r a.1 a.2
  · have hm : r x a.1 ↔ r x a.2 :=
      ⟨fun h => r.trans' h ha, fun h => r.trans' h (r.symm' ha)⟩
    by_cases h : r x a.1
    · simp [linked, ha, (he.mpr (Or.inl h)), h, hm.mp h]
      linarith
    simp [linked, ha, he, h, mt hm.mpr h]
  by_cases h : r x a.1
  · have hn : ¬ r x a.2 := fun k => ha (r.trans' (r.symm' h) k)
    simp [linked, ha, he, h, hn]
    linarith
  by_cases k : r x a.2
  · simp [linked, ha, he, h, k]
    linarith
  simp [linked, ha, he, h, k]

namespace Model

variable {V E : Type*} (P : Model V E) (r : Setoid V) (T : Finset E)

theorem prob_symm (x y : V) : P.prob r T (x,y) = P.prob r T (y,x) := by
  apply P.mean_congr
  intro ω _
  simp only [connect, linked, (r ⊔ links P.ends ω).comm']

variable [Finite V]

theorem merge_reach_bound (hq : 2 ≤ P.q) (a : V × V) (x : V) :
    P.factor r T a * P.prob (r ⊔ wire a) T (x,a.1) ≤
      (P.q-1) * (P.prob r T (x,a.1) + P.prob r T (x,a.2)) := by
  rw [prob, merge_mean, prob, prob, ← mean_add, ← mean_mul, ← mean_mul, ← mean_add]
  refine P.mean_mono _ _ fun ω _ => ?_
  unfold connect
  rw [sup_right_comm, ← mul_assoc, ← one_add_mul]
  exact merge_reach _ a x hq

theorem connectivity_cov [DecidableEq E] (hq : 2 ≤ P.q) (a b : V × V) :
    P.cov r T (P.connect r a) (P.connect r b) ≤
      P.prob r T (a.1,b.1) + P.prob r T (a.2,b.1) := by
  have he := (mul_le_mul_of_nonneg_left (P.explore (Rooted.merge r a) T b)
    (P.factor_pos r T a).le).trans (P.merge_reach_bound r T hq a b.1)
  rw [merge_gain] at he
  have hj := P.mean_nonneg r T (fun ω _ => joinGain_nonneg (r ⊔ links P.ends ω) a b)
  rw [P.prob_symm _ _ a.1, P.prob_symm _ _ a.2]
  exact (mul_le_mul_iff_right₀ (show 0 < P.q-1 by linarith)).mp
    ((le_add_of_nonneg_right hj).trans he)

end Model

end Quench.FK
