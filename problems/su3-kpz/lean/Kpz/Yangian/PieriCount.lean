import Kpz.Yangian.ColumnDistance

/-!
# Counting symplectic Levi weights by exterior degree

The two exterior factors on the general linear side have degrees
a+e and b+e. The remaining symplectic factor has degree c+2d.
The multiplicity on primitive forms is obtained by subtracting the
count in degree r−2. For each d, the two counts cancel unless e
is zero. Hence at most one summand can survive.
-/

open Finset

namespace Kpz.Yangian.Columns

variable {n r a b c k : ℕ}

/-- One degree in the full exterior algebra. -/
def pieri (n r a b c k : ℕ) : ℕ :=
  ∑ d ∈ Finset.range (n-r-c+1),
    ∑ e ∈ Finset.range (r-a-b+1), if k = a+b+c+2*(e+d) then 1 else 0

/-- The corresponding degree two steps down, interpreted as zero
if the requested degree is negative. -/
def previous (n r a b c k : ℕ) : ℕ := if k < 2 then 0 else pieri n r a b c (k-2)

lemma previous_sum (n r a b c k : ℕ) :
    previous n r a b c k =
      ∑ d ∈ Finset.range (n-r-c+1), ∑ e ∈ Finset.range (r-a-b+1),
        if k = a+b+c+2*(e+d+1) then 1 else 0 := by
  unfold previous
  split
  · symm
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
      ite_eq_right (by omega)
  unfold pieri
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> omega

lemma degree_difference (n r a b c : ℕ) :
    pieri n r a b c r = previous n r a b c r +
      ∑ d ∈ Finset.range (n-r-c+1), if r = a+b+c+2*d then 1 else 0 := by
  rw [pieri, previous_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_range_succ', Finset.sum_range_succ, zero_add,
    ite_eq_right (show ¬ r = a+b+c+2*(r-a-b+d+1) by omega), add_zero]
  congr 1
  exact Finset.sum_congr rfl fun e _ => by rw [show e+1+d=e+d+1 by omega]

/-- The primitive multiplicity is nonzero exactly in the range
where the last possible d occurs, and then it is one. -/
theorem primitive_count (n r a b c : ℕ) (k : ℕ)
    (hk : k + previous n r a b c r = pieri n r a b c r) :
    k = 0 ∨ k = 1 ∧ ∃ l, l ≤ n-r-c ∧ r = a+b+c+2*l := by
  rw [degree_difference, add_comm k, Nat.add_left_cancel_iff] at hk
  by_cases he : ∃ l, l ≤ n-r-c ∧ r = a+b+c+2*l
  · obtain ⟨l,hl,hr⟩ := he
    right
    refine ⟨?_,l,hl,hr⟩
    rw [hk, Finset.sum_eq_single_of_mem l (Finset.mem_range.mpr (by omega)), ite_eq_left hr]
    exact fun d _ hd => ite_eq_right (by omega)
  left
  push Not at he
  rw [hk]
  exact Finset.sum_eq_zero fun d hd => ite_eq_right (he d (by have := mem_range.mp hd; omega))

end Kpz.Yangian.Columns
