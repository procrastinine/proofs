import Gacs.FirstDetection

/-!
# Waiting for several first detections

A state specifies the number of completed waits and a list of clocks
that each complete at least one more. A clock may have random outcomes
and may complete several waits at once. We use unnormalized masses
already multiplied by the exponential of the integrated number of
pending clocks times half their common rate.
-/

noncomputable section

open Finset

namespace Gacs.Detection

def discount (n : ℕ) : ℝ := (1/2 : ℝ)^n

theorem discount_pos (n : ℕ) : 0 < discount n := by unfold discount; positivity

theorem discount_le {n m : ℕ} (h : m ≤ n) : discount n ≤ discount m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem half {n m : ℕ} (h : m < n) : discount n ≤ discount m / 2 := by
  refine (discount_le h).trans_eq ?_
  unfold discount
  rw [pow_succ]
  ring

variable {X C : Type*} [Fintype X]

def total (d : X → ℕ) (v : X → ℝ) := ∑ x, discount (d x) * v x

/-- The mass sent from each sector to each new sector by one event.
No Markov assumption on how these amounts are chosen is required. -/
structure Outcome (d : X → ℕ) (hit : X → Prop) (v : X → ℝ) where
  move : X → X → ℝ
  pos : ∀ x y, 0 ≤ move x y
  bounded : ∀ x, ∑ y, move x y ≤ v x
  kept : ∀ x y, move x y ≠ 0 → d x ≤ d y
  detects : ∀ x y, move x y ≠ 0 → hit x → d x < d y

namespace Outcome

variable {d : X → ℕ} {hit : X → Prop} {v : X → ℝ} (o : Outcome d hit v)

def out (y : X) := ∑ x, o.move x y

theorem amount (x : X) : ∑ y, discount (d y) * o.move x y ≤ discount (d x) * v x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (o.bounded x) (discount_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  by_cases h : o.move x y = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_right (discount_le (o.kept x y h)) (o.pos x y)

theorem reduced (x : X) (hx : hit x) :
    ∑ y, discount (d y) * o.move x y ≤ discount (d x) / 2 * v x := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (o.bounded x)
    (div_nonneg (discount_pos _).le (by norm_num)))
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  by_cases h : o.move x y = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_right (half (o.detects x y h hx)) (o.pos x y)

theorem exchange :
    total d o.out = ∑ x, ∑ y, discount (d y) * o.move x y := by
  simp only [total, out, mul_sum]
  rw [sum_comm]

theorem nonincrease : total d o.out ≤ total d v := by
  rw [o.exchange]
  exact sum_le_sum fun x _ => o.amount x

theorem drop [DecidablePred hit] :
    total d o.out - total d v ≤
      ∑ x, if hit x then -(discount (d x) * v x / 2) else 0 := by
  rw [o.exchange, total, ← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  split
  · rename_i h
    linarith [o.reduced x h]
  · exact sub_nonpos.mpr (o.amount x)

end Outcome

variable [Fintype C] [DecidableEq C] (d : X → ℕ) (p : X → Finset C) (v : X → ℝ)

abbrev Rings := ∀ c : C, Outcome d (fun x => c ∈ p x) v

def rate (o : Rings d p v) (γ : ℝ) (x : X) :=
  γ/2 * (p x).card * v x + γ * ∑ c, ((o c).out x - v x)

theorem charge (o : Rings d p v) :
    (∑ c, (total d (o c).out - total d v)) ≤
      ∑ x, (p x).card * (-(discount (d x) * v x / 2)) := by
  refine le_trans (sum_le_sum fun c _ => (o c).drop) ?_
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]

theorem drift (o : Rings d p v) {γ : ℝ} (hγ : 0 ≤ γ) :
    total d (rate d p v o γ) ≤ 0 := by
  have he : total d (rate d p v o γ) =
      (∑ x, discount (d x) * (γ/2 * (p x).card * v x)) +
      γ * ∑ c, (total d (o c).out - total d v) := by
    unfold total rate
    simp only [mul_add, sum_add_distrib, ← sum_sub_distrib]
    congr 1
    rw [sum_comm (s := univ) (t := univ)
      (f := fun c x => discount (d x) * (o c).out x - discount (d x) * v x), mul_sum]
    apply sum_congr rfl
    intro x _
    rw [mul_left_comm]
    simp only [mul_sum, mul_sub]
  rw [he]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (charge d p v o) hγ)).trans ?_
  rw [mul_sum, ← sum_add_distrib]
  apply sum_nonpos
  intro x _
  exact le_of_eq (by ring)

end Gacs.Detection
