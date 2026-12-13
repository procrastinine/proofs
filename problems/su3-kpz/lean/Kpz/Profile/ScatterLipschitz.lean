import Kpz.Profile.ScatterTransport
import Kpz.Profile.ScatterTranslate

/-!
# Comparing arbitrary registers

Uniform rotation estimates give Lipschitz continuity in the sum of
Hilbert–Schmidt distances. The argument changes one coordinate at a
time and also allows changes of rank.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α d : Type} [Fintype α] [DecidableEq α] [Fintype d] [DecidableEq d] [Nonempty d]
  {g : (α → Plane d) → ℝ} {M L : ℝ}

lemma change_coordinate (hL : 0 ≤ L) (hM : M ≤ L) (hm : ∀ p, |g p| ≤ M)
    (hl : ∀ k p u, |g (act k u p) - g p| ≤ L * dist u 1)
    (k : α) (p q : α → Plane d) (he : ∀ j, j ≠ k → q j = p j) :
    |g q - g p| ≤ 2 * L * hn (coord k p - coord k q) := by
  by_cases h : hn (coord k p - coord k q) < 1
  · obtain ⟨u, hu, hd⟩ := transport (p k) (q k) h
    have ha : act k u p = q := by
      funext j
      by_cases hj : j = k
      · subst j
        rw [act_apply, hu]
      exact (act_other hj u p).trans (he j hj).symm
    have hi := hl k p u
    rw [ha] at hi
    exact (hi.trans (mul_le_mul_of_nonneg_left hd hL)).trans_eq (by unfold coord; ring)
  refine (abs_sub _ _).trans ?_
  have h' := le_of_not_gt h
  have hs : |g q| + |g p| ≤ 2 * L := by linarith [hm q, hm p]
  exact hs.trans (le_mul_of_one_le_right (by positivity) h')

lemma partial_lipschitz (hL : 0 ≤ L) (hM : M ≤ L) (hm : ∀ p, |g p| ≤ M)
    (hl : ∀ k p u, |g (act k u p) - g p| ≤ L * dist u 1)
    (S : Finset α) (p q : α → Plane d) (he : ∀ j ∉ S, q j = p j) :
    |g q - g p| ≤ 2 * L * ∑ k ∈ S, hn (coord k p - coord k q) := by
  induction S using Finset.induction_on generalizing p with
  | empty =>
    have hp : q = p := funext fun j => he j (by simp)
    simp [hp]
  | @insert i S hi ih =>
    let r := Function.update p i (q i)
    have hr : r i = q i := Function.update_self _ _ _
    have hr' (j : α) (hj : j ≠ i) : r j = p j := Function.update_of_ne hj _ _
    have h₁ := change_coordinate hL hM hm hl i p r hr'
    have h₂ := ih r (by
      intro j hj
      by_cases h : j = i
      · exact h ▸ hr.symm
      rw [hr' j h]
      exact he j (by simp [h, hj]))
    have hs : (∑ k ∈ S, hn (coord k r - coord k q)) =
        ∑ k ∈ S, hn (coord k p - coord k q) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [coord, hr' k (fun h => hi (h ▸ hk))]
      rfl
    rw [hs] at h₂
    rw [show coord i r = coord i q by rw [coord, hr]; rfl] at h₁
    rw [Finset.sum_insert hi, mul_add, add_comm]
    exact (abs_sub_le (g q) (g r) (g p)).trans (add_le_add h₂ h₁)

theorem register_lipschitz (hL : 0 ≤ L) (hM : M ≤ L) (hm : ∀ p, |g p| ≤ M)
    (hl : ∀ k p u, |g (act k u p) - g p| ≤ L * dist u 1)
    (p q : α → Plane d) : |g q - g p| ≤ 2 * L * frameDistance (p, q) :=
  partial_lipschitz hL hM hm hl Finset.univ p q (by simp)

end Kpz.Profile.Scatter
