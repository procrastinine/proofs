import Gacs.FaultGame

/-!
# Paying for a list of adaptive tests

At each node the available amount for each test is divided among
alternatives. Simultaneous use of one alternative from each list must
obey a product bound for the next transition. The outcome pays for the
amounts at the child. The conclusion is a product estimate for a joint
target even if every new decision reads the entire history.
-/

open Finset
noncomputable section
namespace Gacs.Fault

variable {J X : Type*} [Fintype J] [DecidableEq J] [Fintype X]
    {A : J → Type*} [∀ j, Fintype (A j)]

theorem allocate {p : X → ℝ} (hp : ∀ x, 0 ≤ p x)
    {pay : ∀ j, A j → X → ℝ} {cost : ∀ j, A j → ℝ}
    {v : J → ℝ} {w : J → X → ℝ}
    (hn : ∀ j x, 0 ≤ w j x)
    (hpay : ∀ j y, 0 < p y → w j y ≤ ∑ a, pay j a y)
    (hcost : ∀ j, (∑ a, cost j a) ≤ v j)
    (hc : ∀ j a, 0 ≤ cost j a)
    (h : ∀ a : ∀ j, A j, avg p (fun y => ∏ j, pay j (a j) y) ≤ ∏ j, cost j (a j)) :
    avg p (fun y => ∏ j, w j y) ≤ ∏ j, v j := by
  calc
    _ ≤ avg p (fun y => ∏ j, ∑ a, pay j a y) := by
      apply sum_le_sum
      intro y _
      rcases (hp y).eq_or_lt with h|h
      · rw [← h,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left
        (prod_le_prod₀ (fun j _ => hn j y) (fun j _ => hpay j y h)) h.le
    _ = ∑ a : ∀ j, A j, avg p (fun y => ∏ j, pay j (a j) y) := by
      simp only [avg, Fintype.prod_sum, mul_sum]
      rw [sum_comm]
    _ ≤ ∑ a : ∀ j, A j, ∏ j, cost j (a j) := sum_le_sum fun a _ => h a
    _ ≤ _ := by
      rw [← Fintype.prod_sum]
      exact prod_le_prod₀ (fun j _ => sum_nonneg fun a _ => hc j a) (fun j _ => hcost j)

/-- A certificate at every step. A state may include all of the
observations so far. Remaining time is counted downwards. -/
structure Allocation (K : Policy X) (A : J → Type*) [∀ j, Fintype (A j)]
    (V : ℕ → X → J → ℝ) where
  pay : ℕ → X → ∀ j, A j → X → ℝ
  cost : ℕ → X → ∀ j, A j → ℝ
  nn : ∀ t x j, 0 ≤ V t x j
  kn : ∀ t x y, 0 ≤ K t x y
  cn : ∀ t x j a, 0 ≤ cost t x j a
  receive : ∀ t x j y, 0 < K t x y → V t y j ≤ ∑ a, pay t x j a y
  spend : ∀ t x j, (∑ a, cost t x j a) ≤ V (t+1) x j
  price : ∀ t x (a : ∀ j, A j),
    avg (K t x) (fun y => ∏ j, pay t x j (a j) y) ≤ ∏ j, cost t x j (a j)

variable {K : Policy X} {V : ℕ → X → J → ℝ}

theorem Allocation.bound (P : Allocation K A V) {f : X → ℝ}
    (hf : ∀ x, f x ≤ ∏ j, V 0 x j) (n : ℕ) (x : X) :
    run K f n x ≤ ∏ j, V n x j := by
  induction n generalizing x with
  | zero => exact hf x
  | succ t ih =>
    rw [run]
    exact (avg_mono (P.kn t x) ih).trans
      (allocate (w := fun j y => V t y j) (P.kn t x) (fun j y => P.nn t y j)
        (P.receive t x) (P.spend t x) (P.cn t x) (P.price t x))

end Gacs.Fault
