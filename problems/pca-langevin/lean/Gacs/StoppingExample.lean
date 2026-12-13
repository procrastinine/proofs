import Gacs.FaultBudget

/-!
# Two pitfalls with random prices

A later test may pay one at unit price or zero at zero price, depending
only on earlier observations. These examples are on uniform finite spaces.
-/

open Gacs.Fault
noncomputable section
namespace Gacs.Predictable.Example

def bit (b : Bool) : ℝ := if b then 1 else 0

/-- The first test is a fair coin, with cost `1/2`. The second is the
deterministic zero or unit test chosen after seeing the coin. Its price
is exactly its return. The mean product of the returns exceeds the
mean product of the prices. -/
theorem random_price :
    avg (fun _ : Bool => 1/2) (fun b => (1/2) * bit b) <
    avg (fun _ : Bool => 1/2) (fun b => bit b * bit b) := by
  norm_num [avg,Fintype.sum_bool,bit]

def keep (a b : Bool) (i : Bool) : ℝ :=
  if i then bit a else bit (!a && b)

def outcome (a b : Bool) (i : Bool) := if i then bit a else bit b

/-- Two independent fair coins are tested in separate alternatives.
When one or both succeed only the first success buys a unit test on
the next turn. Every branch respects the terminal budget of `1/2`,
yet the event covered has probability `3/4`. -/
theorem selection :
    (∀ a b, bit (a || b) = ∑ i, outcome a b i * keep a b i) ∧
    (∀ a b, (∑ i, (1/2) * keep a b i) ≤ 1/2) ∧
    (∀ i, avg (fun _ : Bool × Bool => 1/4) (fun w => outcome w.1 w.2 i) = 1/2) ∧
    avg (fun _ : Bool × Bool => 1/4) (fun w => bit (w.1 || w.2)) = 3/4 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a b
    cases a <;> cases b <;> norm_num [bit,outcome,keep,Fintype.sum_bool]
  · intro a b
    cases a <;> cases b <;> norm_num [bit,keep,Fintype.sum_bool]
  · intro i
    cases i <;> norm_num [bit,outcome,avg,Fintype.sum_prod_type,Fintype.sum_bool]
  · norm_num [bit,avg,Fintype.sum_prod_type,Fintype.sum_bool]

end Gacs.Predictable.Example
