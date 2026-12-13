module

public import Monitored.Occupancy

/-!
# An exact second-difference formula

When two counts have the same mean, the difference of expectations
is a weighted sum of second differences. The weights are differences
of expectations of piecewise linear functions with one corner.
-/

@[expose] public section
noncomputable section

open Finset

namespace Monitored.Row

def point (j k : ℕ) := flag (k = j)
def above (j k : ℕ) := flag (j < k)
def hinge (j k : ℕ) : ℝ := max ((k:ℝ) - (j+1:ℝ)) 0

theorem diff_hinge (j : ℕ) : diff (hinge j) = above j := by
  ext k
  by_cases h : j < k
  · have h' : (j:ℝ)+1 ≤ k := by exact_mod_cast h
    simp only [diff, hinge, above, flag_true h, Nat.cast_add, Nat.cast_one]
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · have h' : (k:ℝ) ≤ j := by exact_mod_cast le_of_not_gt h
    simp only [diff, hinge, above, flag_false h, Nat.cast_add, Nat.cast_one]
    rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self]

theorem diff_above (j : ℕ) : diff (above j) = point j := by
  ext k
  rcases lt_trichotomy k j with h | rfl | h
  · simp [diff, above, point, flag_false (show ¬j < k+1 by omega), h.ne, h.not_gt]
  · simp [diff, above, point]
  · simp [diff, above, point, h, show j < k+1 by omega, h.ne']

theorem convex_hinge (n j : ℕ) : ConvexTest n (hinge j) := by
  intro k _
  rw [diff_hinge, diff_above]
  exact flag_nonneg _

theorem of_diff_eq {n : ℕ} {f g : ℕ → ℝ} (h₀ : f 0 = g 0)
    (h : ∀ j < n, diff f j = diff g j) (k : ℕ) (hk : k ≤ n) :
    f k = g k := by
  induction k with
  | zero => exact h₀
  | succ k ih =>
    have hj := h k hk
    unfold diff at hj
    linarith [ih (by omega)]

def expand (n : ℕ) (f : ℕ → ℝ) : ℕ → ℝ :=
  (fun _ => f 0) + diff f 0 • value +
    ∑ j ∈ range (n+1), diff (diff f) j • hinge j

theorem diff_expand (n : ℕ) (f : ℕ → ℝ) :
    diff (expand n f) = (fun _ => diff f 0) +
      ∑ j ∈ range (n+1), diff (diff f) j • above j := by
  ext k
  simp only [expand, diff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, value, Finset.sum_apply,
    Nat.cast_add, Nat.cast_one]
  have h (j : ℕ) := congrFun (diff_hinge j) k
  simp only [diff] at h
  simp_rw [← h, mul_sub, sum_sub_distrib]
  ring

theorem expand_eq (n : ℕ) (f : ℕ → ℝ) (k : ℕ) (hk : k ≤ n+2) :
    expand n f k = f k := by
  apply of_diff_eq (n := n+2) _ _ k hk
  · have he (j : ℕ) : hinge j 0 = 0 := by
      unfold hinge
      exact max_eq_right (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
    simp [expand, value, he]
  intro j hj
  apply of_diff_eq (n := n+1) _ _ j (by omega)
  · simp [diff_expand, above]
  intro i hi
  rw [diff_expand]
  have h (a : ℕ) := congrFun (diff_above a) i
  simp only [diff] at h
  simp only [diff, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_sub_add_left_eq_sub]
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub, h]
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp [point]
  · intro l _ hl
    simp [point, Ne.symm hl]

variable {n : ℕ} {P Q : Dist} {p : ℝ}

theorem Law.expand_avg (h : Law P (n+2)) (f : ℕ → ℝ) :
    P f = f 0 + diff f 0 * P value +
      ∑ j ∈ range (n+1), diff (diff f) j * P (hinge j) := by
  rw [← h.congr (expand_eq n f)]
  simp only [expand, map_add, h.const, map_smul, smul_eq_mul, map_sum]

theorem Law.second (h : Law P (n+2)) (h' : Law Q (n+2))
    (he : P value = Q value) (f : ℕ → ℝ) :
    P f - Q f =
      ∑ j ∈ range (n+1), diff (diff f) j * (P (hinge j) - Q (hinge j)) := by
  rw [h.expand_avg f, h'.expand_avg f, he, add_sub_add_left_eq_sub]
  simp only [mul_sub, sum_sub_distrib]

theorem Law.hinge_lower (h : Law P n) (j : ℕ) :
    max (P value - (j+1:ℝ)) 0 ≤ P (hinge j) := by
  apply max_le
  · rw [← h.const (j+1:ℝ), ← map_sub]
    exact h.mono fun _ _ => le_max_left _ _
  · exact h.pos _ fun _ _ => le_max_right _ _

/-- Fixed-size subsets have the smallest possible count in convex order. -/
theorem concentrated_fixed {m : ℕ} (hm : m ≤ n+2) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hmean : (m:ℝ) = ((n+2:ℕ):ℝ) * p) :
    Concentrated (n+2) p (fixed m) := by
  refine ⟨fixed_law hm, hp, hp', hmean, ?_⟩
  intro f hf
  have hb := bin_law hp hp' (n+2)
  have he : bin p (n+2) value = fixed m value := (bin_mean _ _).trans hmean.symm
  apply sub_nonneg.mp
  rw [hb.second (fixed_law hm) he]
  refine sum_nonneg fun j hj => mul_nonneg (hf j (by rw [mem_range] at hj; omega))
      (sub_nonneg.mpr ?_)
  have h := hb.hinge_lower j
  rw [he] at h
  exact h

end Monitored.Row
