import Gacs.PredictableAllocation
import Gacs.Retries

/-!
# Joint tails for adaptively interleaved attempts

At a single time several procedures may ask for a fresh choice.
The choice of procedure, site and desired answer may depend on the
entire transcript. Only simultaneous upper bounds for specified
sets of misses are used. A procedure that is waiting can continue
on the basis of the results of other procedures.
-/

open Finset
noncomputable section
namespace Gacs.Retry
open Fault

variable {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]

def test (b miss : Bool) : ℝ := if b then if miss then 1 else 0 else 1

def rate (q : ℝ) (b : Bool) : ℝ := if b then 1-q else 1

/-- No hypothesis on the chance of finishing by any given time.
A procedure need only count *completed* attempts. -/
structure Protocol (K : Policy X) (q : J → ℝ) where
  state : ℕ → X → J → State
  read : ℕ → X → J → Bool
  miss : ℕ → X → J → X → Bool
  nn : ∀ j, 0 ≤ q j
  le : ∀ j, q j ≤ 1
  kn : ∀ t x y, 0 ≤ K t x y
  update : ∀ t x j y, 0 < K t x y →
    state t y j = advance (read t x j) (miss t x j y) (state (t+1) x j)
  joint : ∀ t x (a : J → Bool),
    avg (K t x) (fun y => ∏ j, test (a j) (miss t x j y)) ≤
      ∏ j, rate (q j) (a j)

def amount (q : ℝ) (r : Bool) (s : State) (b : Bool) :=
  if b then value q (advance r true s) - value q (advance r false s)
  else value q (advance r false s)

theorem amount_nn {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (r : Bool) (s : State) (b : Bool) :
    0 ≤ amount q r s b := by
  cases b
  · exact nn hq hu _
  · exact sub_nonneg.mpr (miss_worse hq hu _ _)

namespace Protocol
variable {K : Policy X} {q : J → ℝ} (P : Protocol K q)

def coefficient (t : ℕ) (x : X) (j : J) := amount (q j) (P.read t x j) (P.state (t+1) x j)

def allocation : Allocation K (fun _ : J => Bool)
    (fun t x j => value (q j) (P.state t x j)) where
  pay t x j b y := P.coefficient t x j b * test b (P.miss t x j y)
  cost t x j b := P.coefficient t x j b * rate (q j) b
  nn _ _ j := Retry.nn (P.nn j) (P.le j) _
  kn := P.kn
  cn t x j b := mul_nonneg (amount_nn (P.nn j) (P.le j) _ _ b)
    (by cases b <;> simp [rate,P.le j])
  receive := by
    intro t x j y hy
    rw [P.update t x j y hy]
    cases P.miss t x j y <;> simp [coefficient,amount,test]
  spend := by
    intro t x j
    simp only [Fintype.sum_bool, coefficient, amount, rate, Bool.false_eq_true, ite_false,
      ite_true, mul_one]
    rw [mul_comm,add_comm]
    exact (split (q j) _ _).le
  price := by
    intro t x a
    let c := ∏ j, P.coefficient t x j (a j)
    have hc : 0 ≤ c := prod_nonneg fun j _ => amount_nn (P.nn j) (P.le j) _ _ _
    simp only [prod_mul_distrib,avg]
    change (∑ y, K t x y * (c * ∏ j, test (a j) (P.miss t x j y))) ≤ c * ∏ j, rate (q j) (a j)
    have eq (f : X → ℝ) : (∑ y, K t x y * (c * f y)) = c * (∑ y, K t x y * f y) := by
      rw [mul_sum]
      exact sum_congr rfl fun y _ => mul_left_comm _ _ _
    rw [eq]
    exact mul_le_mul_of_nonneg_left (P.joint t x a) hc

def short (x : X) : Prop := ∀ j, (P.state 0 x j).left = [] ∧ 0 < (P.state 0 x j).need

open scoped Classical in
/-- Probability that all procedures finish with too few successes.
The right side is the product of the individual independent lower tails. -/
theorem bound (t : ℕ) (x : X) :
    run K (fun y => if P.short y then 1 else 0) t x ≤
      ∏ j, price (q j) (P.state t x j).left (P.state t x j).need := by
  apply P.allocation.bound _ t x
  intro y
  split
  next h =>
    exact (prod_eq_one fun j _ => by simp [value,(h j).1,price,(h j).2.ne']).ge
  next => exact prod_nonneg fun j _ => Retry.nn (P.nn j) (P.le j) _

end Protocol
end Gacs.Retry
