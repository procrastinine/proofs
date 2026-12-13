import Gacs.CA

/-!
# Creating a line, then growing from a protected site

A random set of clean blocks is available for independent trials. A lower
bound on the expected size of that set suffices. After one block succeeds,
progress along a given path only needs a lower bound on the conditional
chance of making the next step. The future trials may be correlated.
-/

noncomputable section
open Finset

namespace Gacs.Growth

theorem inverse_failure {a : ℝ} (_ha : 0 ≤ a) (hu : a ≤ 1) (k : ℕ) :
    (1-a)^k * (1+(k:ℝ)*a) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Nat.cast_succ]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr hu) k)) ih
    nlinarith [mul_nonneg (by positivity : 0 ≤ (k:ℝ)+1) (sq_nonneg a)]

theorem clean_blocks {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (K : Ω → ℕ)
    (N : ℕ) (hk : ∀ ω, K ω ≤ N) (hp : ∀ ω, 0 ≤ p ω)
    {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) :
    (∑ ω, p ω * K ω) * a / (1+(N:ℝ)*a) ≤
       ∑ ω, p ω * (1 - (1-a)^K ω) := by
  rw [sum_mul, sum_div]
  apply sum_le_sum
  intro ω _
  rw [mul_assoc, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hp ω)
  have h : (K ω : ℝ) ≤ N := by exact_mod_cast hk ω
  refine le_trans (div_le_div_of_nonneg_left (by positivity)
    (by positivity : 0 < 1+(K ω:ℝ)*a)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h ha))) ?_
  rw [div_le_iff₀ (by positivity)]
  linarith [inverse_failure ha hu (K ω)]

def score (l : ℕ) := (2:ℝ)^l-1

theorem score_pos (l : ℕ) : 0 ≤ score l :=
  sub_nonneg.mpr (one_le_pow₀ (by norm_num))

theorem score_mono {m l : ℕ} (h : m ≤ l) : score m ≤ score l :=
  sub_le_sub_right (pow_le_pow_right₀ (by norm_num) h) _

theorem score_half {m l : ℕ} (h : m < l) : score m ≤ score l / 2 := by
  have h₁ : score (m+1) ≤ score l := score_mono h
  unfold score at *
  rw [pow_succ] at h₁
  linarith

variable {X : Type*} [Fintype X]

/-- `need x` counts the steps still required from history state `x`. -/
structure Advance (need : X → ℕ) (b : ℝ) (p : X → ℝ) where
  move : X → X → ℝ
  pos : ∀ x y, 0 ≤ move x y
  mass : ∀ x, ∑ y, move x y = p x
  safe : ∀ x y, move x y ≠ 0 → need y ≤ need x
  chance : ∀ x, need x ≠ 0 →
    b * p x ≤ ∑ y with need y < need x, move x y

namespace Advance

variable {need : X → ℕ} {p : X → ℝ} {b : ℝ} (r : Advance need b p)

def next (y : X) := ∑ x, r.move x y

theorem row (x : X) :
    ∑ y, r.move x y * score (need y) ≤ (1-b/2) * (p x * score (need x)) := by
  have he (y : X) :
      r.move x y * score (need y) ≤ r.move x y * score (need x) -
        (if need y < need x then r.move x y else 0) * (score (need x) / 2) := by
    by_cases h : r.move x y = 0
    · simp [h]
    split
    · rename_i hl
      linarith [mul_le_mul_of_nonneg_left (score_half hl) (r.pos x y)]
    · rw [zero_mul, sub_zero]
      exact mul_le_mul_of_nonneg_left (score_mono (r.safe x y h)) (r.pos x y)
  refine le_trans (sum_le_sum (fun y _ => he y)) ?_
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, ← sum_filter, r.mass]
  by_cases h : need x = 0
  · simp [h, score]
  have h₁ := mul_le_mul_of_nonneg_right (r.chance x h) (score_pos (need x))
  linarith

theorem contracts :
    ∑ y, r.next y * score (need y) ≤ (1-b/2) * ∑ x, p x * score (need x) := by
  simp only [next, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun x _ => r.row x

end Advance

theorem persistent (need : X → ℕ) {b : ℝ} (hb : b ≤ 1)
    (p : ℕ → X → ℝ) (hp : ∀ i x, 0 ≤ p i x) (hinit : ∑ x, p 0 x = 1)
    (r : ∀ i, Advance need b (p i)) (next : ∀ i, p (i+1) = (r i).next)
    (l : ℕ) (size : ∀ x, p 0 x ≠ 0 → need x ≤ l) (n : ℕ) :
    ∑ x with 0 < need x, p n x ≤ (1-b/2)^n * (2:ℝ)^l := by
  have each (i : ℕ) : ∑ x, p i x * score (need x) ≤ (1-b/2)^i * (2:ℝ)^l := by
    induction i with
    | zero =>
      rw [pow_zero, one_mul]
      calc
        _ ≤ ∑ x, p 0 x * (2:ℝ)^l := by
          apply sum_le_sum
          intro x _
          by_cases h : p 0 x = 0
          · simp [h]
          exact mul_le_mul_of_nonneg_left ((score_mono (size x h)).trans
            (sub_le_self _ zero_le_one)) (hp 0 x)
        _ = _ := by rw [← sum_mul, hinit, one_mul]
    | succ i ih =>
      rw [next, pow_succ', mul_assoc]
      exact (r i).contracts.trans (mul_le_mul_of_nonneg_left ih (by linarith))
  rw [sum_filter]
  refine le_trans (sum_le_sum ?_) (each n)
  intro x _
  split
  · rename_i h
    have he : 1 ≤ score (need x) := by
      have := score_mono (show 1 ≤ need x from h)
      unfold score at this ⊢
      linarith
    exact le_mul_of_one_le_right (hp n x) he
  · exact mul_nonneg (hp n x) (score_pos _)

end Gacs.Growth
