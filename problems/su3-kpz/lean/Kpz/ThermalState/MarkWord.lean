import Kpz.ThermalState.MarkDominated

/-!
# Marking a bond inside a general product observable

All sites, including the outer intervals, may carry nontrivial
matrices. The first block containing the bond's left site either
covers its right site as well or forces a further independent block.
Summing over complete blocks before that point restores a free
weighted Gibbs interval on the left.
-/

noncomputable section
open Finset Filter Topology
namespace Kpz.ThermalState.Block

open Kpz.Setting
variable {d : ℕ} [NeZero d] (η : Bond d) (β : ℝ) (S : Scale (Z η β))

/-- Two possible marked-block contractions with the same margins. -/
def core (x : Word d) (i j : ℕ) :=
  part η β S x 0 (i+j+1) +
    part η β S x 0 i * part η β S (skip x (i+1)) 0 j

def reached (x : Word d) (i r : ℕ) :=
  ∑ j ∈ range (r+1), core η β S x i j *
    total η β S (skip x (i+j+2)) 0 (r-j)

theorem step_zero (x : Word d) (m : ℕ) :
    total η β S x 0 (m+1) = ∑ i ∈ range (m+1), part η β S x 0 i *
      total η β S (skip x (i+1)) 0 (m-i) := by
  simp only [total_step, Nat.sub_zero, Nat.zero_sub]

theorem reached_step (x : Word d) (l r : ℕ) :
    (∑ j ∈ range (r+2), part η β S x 0 (l+j) *
      total η β S (skip x (l+j+1)) 0 (l+r+1-(l+j))) = reached η β S x l r := by
  rw [sum_range_succ', Nat.add_zero l, show l+r+1-l = r+1 by omega, step_zero,
    Finset.mul_sum]
  simp only [reached, core, add_mul, sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun j _ => ?_) (sum_congr rfl fun j _ => ?_)
  · rw [show l+(j+1) = l+j+1 by omega, show l+r+1-(l+j+1) = r-j by omega]
  · rw [skip_skip, show l+1+(j+1) = l+j+2 by omega, mul_assoc]

theorem core_step (x : Word d) (l r : ℕ) :
    total η β S x 0 (l+r+2) = reached η β S x l r +
      ∑ p ∈ range l, part η β S x 0 p *
        total η β S (skip x (p+1)) 0 (l-p-1+r+2) := by
  rw [step_zero, show l+r+1+1 = l+(r+2) by omega, sum_range_add, reached_step, add_comm]
  refine congrArg (_ + ·) (sum_congr rfl fun p hp => ?_)
  have h := mem_range.mp hp
  rw [show l+r+1-p = l-p-1+r+2 by omega]

theorem left_free (x : Word d) (l r : ℕ) :
    total η β S x 0 (l+r+2) =
      ∑ i ∈ range (l+1), total η β S x 0 (l-i) * reached η β S (skip x (l-i)) i r := by
  induction l using Nat.strong_induction_on generalizing x with
  | ind l ih =>
    rw [core_step, sum_range_succ, Nat.sub_self, total_zero, one_mul, skip_zero, add_comm]
    refine congrArg (· + _) ?_
    calc
      _ = ∑ p ∈ range l, ∑ i ∈ range (l-p), part η β S x 0 p *
          (total η β S (skip x (p+1)) 0 (l-p-1-i) * reached η β S (skip x (l-i)) i r) := by
        refine sum_congr rfl fun p hp => ?_
        have h := mem_range.mp hp
        rw [ih _ (by omega), show l-p-1+1 = l-p by omega, Finset.mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have h' := mem_range.mp hi
        rw [skip_skip, show p+1+(l-p-1-i) = l-i by omega]
      _ = _ := by
        rw [triangle]
        refine sum_congr rfl fun i hi => ?_
        have h := mem_range.mp hi
        have he := step_zero η β S x (l-i-1)
        rw [show l-i-1+1 = l-i by omega] at he
        rw [he, Finset.sum_mul]
        refine sum_congr rfl fun p _ => ?_
        rw [mul_assoc, show l-p-1-i = l-i-1-p by omega]

end Kpz.ThermalState.Block
