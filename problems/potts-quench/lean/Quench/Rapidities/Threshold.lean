module

public import Quench.Rapidities.Solution
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Equality at the edge of a staircase step
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

variable {p : ℝ × ℝ}

theorem count_integer (u : Fin n → ℝ) (x : ℝ) :
    ∃ k : ℕ, k ≤ n ∧ count u x = (k:ℝ) - n/2 := by
  refine ⟨(Finset.univ.filter fun i => u i ≤ x).card,?_,?_⟩
  · simpa using Finset.card_le_univ (Finset.univ.filter fun i => u i ≤ x)
  rw [count,sum_boole]

theorem count_at_root (hu : StrictMono u) (j : Fin n) :
    count u (u j) = quantum j + 1/2 := by
  exact mem_of_mem_nhdsWithin self_mem_Ici (count_right hu j)

theorem quantum_mono (n : ℕ) : StrictMono (quantum (n := n)) := by
  intro i j hij
  have ht : (i.val:ℝ) < j.val := by exact_mod_cast hij
  unfold quantum;linarith

theorem quantum_injective (n : ℕ) : Function.Injective (quantum (n := n)) :=
  (quantum_mono n).injective

theorem threshold {z : ℝ → ℝ}
    (ho : -(n:ℝ)/2-(1/2-c) < z x ∧ z x < n/2+(1/2+c))
    (he : |deviation u z c x| = 1/2) : ∃ j : Fin n, z x = quantum j+c := by
  obtain ⟨k,hk,hc⟩ := count_integer u x
  rw [deviation,discrepancy,hc] at he
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1/2)).mp he with hl|hl
  · have h : k < n := by
      refine lt_of_le_of_ne hk ?_
      rintro rfl
      linarith [ho.2]
    exact ⟨⟨k,h⟩, by simp only [quantum];linarith⟩
  cases k with
  | zero => norm_num at hl;linarith [ho.1]
  | succ k =>
    have h : k < n := by omega
    exact ⟨⟨k,h⟩,by simp only [quantum];push_cast at hl;linarith⟩

/-- A contact away from a prescribed jump would be an extremum and
would have positive derivative at the same time. -/
theorem Good.strict (h : Good p u) (hp : p ∈ region) (d : DressAt p.1)
    (hx : x ∉ Set.range u) : |deviation u (ray p.1 u) p.2 x| < 1/2 := by
  refine lt_of_le_of_ne (h.bound x) fun he => ?_
  obtain ⟨j,hj⟩ := threshold (h.outer hp d x) he
  have hz := (h.filled hp d).regular hx
  have hs : 0 < deriv (deviation u (ray p.1 u) p.2) x := by
    rw [hz.deriv];exact h.crossing hp d hj
  have ht : IsLocalExtr (deviation u (ray p.1 u) p.2) x := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1/2)).mp he with ha|ha
    · exact Or.inr (.of_forall fun y => (abs_le.mp (h.bound y)).2.trans_eq ha.symm)
    exact Or.inl (.of_forall fun y => ha.trans_le (abs_le.mp (h.bound y)).1)
  exact hs.ne' ht.deriv_eq_zero

end Quench.Bethe
end
