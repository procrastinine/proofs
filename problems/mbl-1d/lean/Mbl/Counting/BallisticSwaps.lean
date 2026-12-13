module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Tactic.NoncommRing

/-!
# Cancellation of the exchange current in the interior

In every representation of the adjacent transpositions the commutator of
their sum with the sum of consecutive commutators is an endpoint difference.
Only relations among the finitely many transpositions in the box are used.
-/

@[expose] public section

namespace Mbl.Counting.Ballistic

open Finset

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] {P : ℕ → A} {n : ℕ}

/-- Relations for the swaps numbered 0 through n on n+2 sites. -/
structure Swaps (P : ℕ → A) (n : ℕ) : Prop where
  invol : ∀ i ≤ n, P i * P i = 1
  far : ∀ i j, i+1 < j → j ≤ n → Commute (P i) (P j)
  braid : ∀ i < n, P i * P (i+1) * P i = P (i+1) * P i * P (i+1)

/-- The three-site term reduces to a first difference by the braid relation. -/
theorem swap_pair {x y : A} (hx : x*x = 1) (hy : y*y = 1)
    (h : x*y*x = y*x*y) : ⁅x+y, ⁅x,y⁆⁆ = (2:ℕ) • (y-x) := by
  calc
    _ = (x*x)*y + y*(x*x) - ((y*y)*x + x*(y*y)) +
        (y*x*y - x*y*x) + (y*x*y - x*y*x) := by
      simp only [Ring.lie_def]
      noncomm_ring
    _ = _ := by rw [hx,hy,h,one_mul,mul_one,one_mul,mul_one,two_smul]; abel

private theorem separated {x y z : A} (h : Commute x y) (g : Commute x z) :
    ⁅x, ⁅y,z⁆⁆ = 0 := by
  rw [leibniz_lie,commute_iff_lie_eq.mp h,commute_iff_lie_eq.mp g,zero_lie,lie_zero,add_zero]

private theorem cross (h : Swaps P (n+1)) :
    ⁅∑ i ∈ range n, P i, ⁅P n,P (n+1)⁆⁆ +
      ⁅P (n+1), ∑ i ∈ range n, ⁅P i,P (i+1)⁆⁆ = 0 := by
  rw [sum_lie,lie_sum,← sum_add_distrib]
  refine sum_eq_zero fun i hi => ?_
  have hi' := mem_range.mp hi
  have hg := h.far i (n+1) (by omega) le_rfl
  rcases Nat.eq_or_lt_of_le hi' with he | hl
  · rw [show i+1 = n from he]
    have hj := lie_jacobi (P i) (P n) (P (n+1))
    rwa [commute_iff_lie_eq.mp hg.symm,lie_zero,add_zero] at hj
  · rw [separated (h.far i n hl (by omega)) hg,
      separated hg.symm (h.far (i+1) (n+1) (by omega) le_rfl).symm,add_zero]

private theorem split_last (a x y k : A) :
    ⁅a+x+y,k+⁅x,y⁆⁆ = ⁅a+x,k⁆ + (⁅a,⁅x,y⁆⁆ + ⁅y,k⁆) + ⁅x+y,⁅x,y⁆⁆ := by
  simp only [lie_add,add_lie]
  abel

/-- Exact cancellation of the bulk current, including the four-site terms. -/
theorem Swaps.telescoping (h : Swaps P n) :
    ⁅∑ i ∈ range (n+1), P i, ∑ i ∈ range n, ⁅P i,P (i+1)⁆⁆ =
      (2:ℕ) • (P n-P 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih ⟨fun i hi => h.invol i (by omega),
      fun i j hij hj => h.far i j hij (by omega),fun i hi => h.braid i (by omega)⟩
    rw [sum_range_succ] at prev
    rw [sum_range_succ,sum_range_succ _ n,sum_range_succ _ n,split_last,prev,cross h,
      swap_pair (h.invol n (by omega)) (h.invol (n+1) le_rfl) (h.braid n (by omega))]
    abel

end Mbl.Counting.Ballistic

