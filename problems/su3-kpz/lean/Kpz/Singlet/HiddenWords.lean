import Kpz.Singlet.Walk

/-!
# Reduced words for the hidden density (lem:hidden)

The local approximant `σ_0^{(r)}` of lem:hidden(ii) compares the letter `w_0` with the last
letter of the reduced word `u` of `w_{-r} ⋯ w_{-1}` (the first edge of the geodesic from `x_{-1}`
back towards `x_{-r-1}`). This file contains the combinatorics of reduced words that the
approximants need, and the exponential bound on the probability that the walk is near the root.

* `tgt u`: the last letter of `u`, or `0` if `u` is empty (the convention of lem:hidden(ii)).
* `pushF a s`: prepending a letter to a reduced word; `red_cons`: `red (a :: v) = pushF a (red v)`;
  `tgt_pushF`: the last letter survives if the word has length at least two;
  `red_append_pair`: an adjacent pair of equal letters cancels anywhere in a word.
* `tgt_push_tgt`, `tgt_push_of_ne`: the last letter after one more step.
* `avg_pow_dep_le`: `E (2/3)^{R_n} ≤ (17/18)^n` for `d ≥ 3`, and `avg_dep_le_le`:
  `P(R_n ≤ k) ≤ (3/2)^k (17/18)^n` (the geometric bound of the proof of lem:hidden(ii), with
  explicit constants, from one-step recursions instead of Hoeffding's inequality).
-/

noncomputable section
open Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Kpz.Singlet

variable {d : ℕ}

/-! ### Last letters and prepending -/

/-- The last letter of a word, or the letter `0` for the empty word. -/
def tgt [NeZero d] (u : List (Fin d)) : Fin d := u.getLast?.getD 0

/-- Prepend a letter to a reduced word, cancelling it against an equal first letter. -/
def pushF (a : Fin d) (s : List (Fin d)) : List (Fin d) :=
  if s.head? = some a then s.tail else a :: s

theorem push_pushF (a b : Fin d) (s : List (Fin d)) : push (pushF a s) b = pushF a (push s b) := by
  match s with
  | [] =>
    by_cases h : a = b
    · subst h; simp [push, pushF]
    · simp [push, pushF, h, Ne.symm h]
  | [c] =>
    by_cases h1 : c = a <;> by_cases h2 : c = b
    · subst h1; subst h2; simp [push, pushF]
    · subst h1; simp [push, pushF, h2]
    · subst h2; simp [push, pushF, h1]
    · simp [push, pushF, h1, h2]
  | c :: c' :: t =>
    by_cases h1 : c = a
    · subst h1
      by_cases h2 : (c' :: t).getLast? = some b
      · simp [push, pushF, h2, List.getLast?_cons_cons]
      · simp [push, pushF, h2, List.getLast?_cons_cons]
    · by_cases h2 : (c' :: t).getLast? = some b
      · simp [push, pushF, h1, h2, List.getLast?_cons_cons]
      · simp [push, pushF, h1, h2, List.getLast?_cons_cons]

theorem red_cons (a : Fin d) (v : List (Fin d)) : red (a :: v) = pushF a (red v) := by
  induction v using List.reverseRecOn with
  | nil => simp [red, pushF]
  | append_singleton v b ih =>
    rw [← List.cons_append, red_concat, ih, push_pushF, red_concat]

theorem length_pushF_le (a : Fin d) (s : List (Fin d)) : (pushF a s).length ≤ s.length + 1 := by
  unfold pushF; split_ifs
  · simp; omega
  · simp

theorem length_red_cons_le (a : Fin d) (v : List (Fin d)) :
    (red (a :: v)).length ≤ (red v).length + 1 := by
  rw [red_cons]; exact length_pushF_le a _

theorem tgt_pushF [NeZero d] (a : Fin d) {s : List (Fin d)} (hs : 2 ≤ s.length) :
    tgt (pushF a s) = tgt s := by
  match s, hs with
  | c :: c' :: t, _ =>
    unfold pushF tgt
    split_ifs <;> simp [List.getLast?_cons_cons]

theorem tgt_red_cons [NeZero d] (a : Fin d) {v : List (Fin d)} (hv : 2 ≤ (red v).length) :
    tgt (red (a :: v)) = tgt (red v) := by
  rw [red_cons, tgt_pushF a hv]

/-- An adjacent pair of equal letters cancels anywhere in a word. -/
theorem red_append_pair (x y : List (Fin d)) (a : Fin d) :
    red (x ++ a :: a :: y) = red (x ++ y) := by
  have e1 : red (x ++ a :: a :: y) = y.foldl push (red (x ++ [a, a])) := by
    rw [show x ++ a :: a :: y = (x ++ [a, a]) ++ y by simp, red, List.foldl_append]; rfl
  have e2 : red (x ++ [a, a]) = red x := by
    rw [show x ++ [a, a] = (x ++ [a]) ++ [a] by simp, red_concat, red_concat,
      push_push (reduced_red x)]
  rw [e1, e2, red, red, List.foldl_append]

theorem getLast?_eq_tgt [NeZero d] {s : List (Fin d)} (hs : s ≠ []) : s.getLast? = some (tgt s) := by
  unfold tgt
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (mt List.getLast?_eq_none_iff.1 hs)
  rw [hx]; rfl

/-- One step back along the last letter: the new last letter is different. -/
theorem tgt_push_tgt [NeZero d] {s : List (Fin d)} (hs : Reduced s) (h2 : 2 ≤ s.length) :
    tgt (push s (tgt s)) ≠ tgt s := by
  have hne : s ≠ [] := by rintro rfl; simp at h2
  rw [push_of_last (getLast?_eq_tgt hne)]
  obtain ⟨s', c, rfl⟩ : ∃ s' c, s = s' ++ [c] := ⟨s.dropLast, s.getLast hne,
    (List.dropLast_append_getLast hne).symm⟩
  have hs' : s' ≠ [] := by rintro rfl; simp at h2
  have htc : tgt (s' ++ [c]) = c := by simp [tgt]
  rw [htc, List.dropLast_concat]
  intro h
  have := (List.isChain_append.1 hs).2.2 (tgt s') (getLast?_eq_tgt hs') c (by simp)
  exact this h

/-- One step along a letter different from the last letter: it becomes the last letter. -/
theorem tgt_push_of_ne [NeZero d] {s : List (Fin d)} {b : Fin d} (hb : b ≠ tgt s) (hs : s ≠ []) :
    tgt (push s b) = b := by
  have : s.getLast? ≠ some b := by
    rw [getLast?_eq_tgt hs]; intro h; exact hb (Option.some.inj h).symm
  rw [push_of_not_last this]; simp [tgt]

/-! ### The walk near the root -/

theorem avg_pow_dep_le (hd : 3 ≤ d) {L : ℕ} :
    ∀ n, n ≤ L → avg (fun w : Config d L => (2 / 3 : ℝ) ^ dep w n) ≤ (17 / 18) ^ n := by
  have hd0 : 0 < d := by omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  intro n
  induction n with
  | zero =>
    intro _
    simp only [dep, stk_zero, List.length_nil, pow_zero]
    rw [avg_const hd0]
  | succ n ih =>
    intro hn
    rw [avg_dep_succ hd0 (by omega)]
    calc _ ≤ avg (fun w : Config d L => (17 / 18 : ℝ) * (2 / 3 : ℝ) ^ dep w n) := by
          refine avg_mono fun w => ?_
          split_ifs with h
          · have : dep w n = 0 := by simp [dep, h]
            rw [this, pow_zero, mul_one, pow_one]
            rw [show (d : ℝ) * (2 / 3) / d = 2 / 3 by field_simp]
            norm_num
          · obtain ⟨k, hk⟩ : ∃ k, dep w n = k + 1 := by
              have : dep w n ≠ 0 := by simpa [dep] using h
              exact ⟨dep w n - 1, by omega⟩
            rw [hk, show k + 1 - 1 = k by omega, div_le_iff₀ (by positivity : (0 : ℝ) < d)]
            have hp : (0 : ℝ) ≤ (2 / 3) ^ k := by positivity
            have e1 : (2 / 3 : ℝ) ^ (k + 1 + 1) = (2 / 3) ^ k * (4 / 9) := by ring
            have e2 : (2 / 3 : ℝ) ^ (k + 1) = (2 / 3) ^ k * (2 / 3) := by ring
            rw [e1, e2]
            nlinarith
      _ = (17 / 18) * avg (fun w : Config d L => (2 / 3 : ℝ) ^ dep w n) := avg_mul_left _ _
      _ ≤ (17 / 18) * (17 / 18) ^ n := by
          have := ih (by omega); nlinarith
      _ = (17 / 18) ^ (n + 1) := by ring

/-- `P(R_n ≤ k) ≤ (3/2)^k (17/18)^n`. -/
theorem avg_dep_le_le (hd : 3 ≤ d) {L n : ℕ} (hn : n ≤ L) (k : ℕ) :
    avg (fun w : Config d L => if dep w n ≤ k then (1 : ℝ) else 0) ≤ (3 / 2) ^ k * (17 / 18) ^ n := by
  calc _ ≤ avg (fun w : Config d L => (3 / 2 : ℝ) ^ k * (2 / 3 : ℝ) ^ dep w n) := by
        refine avg_mono fun w => ?_
        split_ifs with h
        · obtain ⟨j, hj⟩ : ∃ j, k = dep w n + j := ⟨k - dep w n, by omega⟩
          rw [hj, pow_add]
          have : (3 / 2 : ℝ) ^ dep w n * (2 / 3) ^ dep w n = 1 := by
            rw [← mul_pow]; norm_num
          have h2 : (1 : ℝ) ≤ (3 / 2) ^ j := one_le_pow₀ (by norm_num)
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3) (dep w n)]
        · positivity
    _ = (3 / 2) ^ k * avg (fun w : Config d L => (2 / 3 : ℝ) ^ dep w n) := avg_mul_left _ _
    _ ≤ (3 / 2) ^ k * (17 / 18) ^ n :=
        mul_le_mul_of_nonneg_left (avg_pow_dep_le hd n hn) (by positivity)

end Kpz.Singlet
