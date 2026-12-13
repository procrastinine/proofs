module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Scales for a decreasing error profile

Select the first later index where the error has dropped by a factor
of four. The square roots then halve at each step. At every skipped
index the preceding selected error is at most four times as large.
If the error reaches zero the selected sequence continues with the
remaining consecutive indices.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Filter
open scoped Topology

variable {e : ℕ → ℝ} {k : ℕ → ℕ}

/-- A strictly increasing sequence of indices with controlled errors
both at the chosen scales and at all intermediate ones. -/
structure Scales (e : ℕ → ℝ) (k : ℕ → ℕ) : Prop where
  start : k 0 = 0
  strict : StrictMono k
  quarter : ∀ n, e (k (n+1)) ≤ e (k n) / 4
  first : ∀ n m, k n < m → m < k (n+1) → e (k n) / 4 < e m

theorem exists_scales (hn : ∀ n, 0 ≤ e n) (hm : Antitone e)
    (he : Tendsto e atTop (𝓝 0)) : ∃ k, Scales e k := by
  classical
  have step (m : ℕ) : ∃ l, m < l ∧ e l ≤ e m / 4 := by
    rcases (hn m).eq_or_lt with h | h
    · refine ⟨m+1, by omega, ?_⟩
      linarith [hm (Nat.le_succ m)]
    · obtain ⟨l, hl, ht⟩ :=
        ((eventually_gt_atTop m).and (he.eventually (gt_mem_nhds (by positivity : 0 < e m / 4)))).exists
      exact ⟨l, hl, ht.le⟩
  let f (m : ℕ) := Nat.find (step m)
  have hf (m : ℕ) : m < f m ∧ e (f m) ≤ e m / 4 := Nat.find_spec (step m)
  have hf' (m j : ℕ) (h : j < f m) : ¬ (m < j ∧ e j ≤ e m / 4) :=
    Nat.find_min (step m) h
  let k : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ m => f m)
  have hs (n : ℕ) : k n < k (n+1) ∧ e (k (n+1)) ≤ e (k n) / 4 := hf (k n)
  refine ⟨k, rfl, strictMono_nat_of_lt_succ fun n => (hs n).1, fun n => (hs n).2,
    fun n m h1 h2 => ?_⟩
  exact lt_of_not_ge fun h => hf' (k n) m h2 ⟨h1, h⟩

theorem Scales.preceding (h : Scales e k) (hn : ∀ n, 0 ≤ e n) (m : ℕ) :
    ∃ n, k n ≤ m ∧ m < k (n+1) ∧ e (k n) ≤ 4 * e m := by
  let n := Nat.findGreatest (fun i => k i ≤ m) m
  have h1 : k n ≤ m := Nat.findGreatest_spec (P := fun i => k i ≤ m)
    (Nat.zero_le m) (by rw [h.start]; omega)
  have h2 : m < k (n+1) := by
    by_contra! hl
    have hu : n+1 ≤ m := (h.strict.id_le (n+1)).trans hl
    have he : n+1 ≤ n := Nat.le_findGreatest (P := fun i => k i ≤ m) hu hl
    omega
  refine ⟨n, h1, h2, ?_⟩
  rcases h1.eq_or_lt with he | he
  · rw [he]
    linarith [hn m]
  · linarith [h.first n m he h2]

theorem Scales.halving (h : Scales e k) (hn : ∀ n, 0 ≤ e n) (n : ℕ) :
    Real.sqrt (e (k (n+1))) ≤ Real.sqrt (e (k n)) / 2 := by
  rw [Real.sqrt_le_iff, div_pow, Real.sq_sqrt (hn _)]
  exact ⟨by positivity, by norm_num; exact h.quarter n⟩

theorem Scales.tail (h : Scales e k) (hn : ∀ n, 0 ≤ e n) (n j : ℕ) :
    Real.sqrt (e (k (n+j))) ≤ Real.sqrt (e (k n)) / 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, pow_succ, div_mul_eq_div_div]
    exact (h.halving hn (n+j)).trans (div_le_div_of_nonneg_right ih (by norm_num))

end Mbl.TraceBasis
