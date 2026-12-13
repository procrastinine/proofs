module

public import Kpz.Profile.WavePainleveSegment

/-!
# Using the same scalar approximation on subintervals

Dropping initial entries changes the first knot and leaves the
polynomial spline unchanged on the rest of its interval. At the
first retained knot this uses equality of the endpoint data.
-/

@[expose] public section

noncomputable section

open Set

namespace Kpz.Profile.Painleve

variable {c : ℤ} {u : Seed} {us : List Seed} {s : ℝ}

lemma next_grid (ht : c+2*((u::us).length:ℤ) = 193) :
    c+2+2*(us.length:ℤ) = 193 := by
  simp only [List.length_cons,Int.natCast_add,Int.natCast_one] at ht
  omega

lemma knot_step (c : ℤ) : knot c ≤ knot (c+2) := by
  simp only [knot,Int.cast_add,Int.cast_ofNat]
  linarith

lemma knot_add (c : ℤ) (n : ℕ) : knot c ≤ knot (c+2*(n:ℤ)) := by
  simp only [knot,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  linarith only [Nat.cast_nonneg (α:=ℝ) n]

lemma next_knot {n : ℕ} (c : ℤ) : c+2*((↑(n+1)):ℤ) = c+2+2*(n:ℤ) := by omega

lemma first_value (hc : s ≤ knot (c+2)) :
    spline c (u::us) s = piece c (u.coefficients c (joint us)) s := by
  rw [spline,splice_left hc]

lemma remaining (ht : c+2*((u::us).length:ℤ) = 193) (hc : check c (u::us) = true)
    (hs : knot (c+2) ≤ s) : spline c (u::us) s = spline (c+2) us s := by
  simp only [check,Bool.and_eq_true] at hc
  have he := (check_correct hc.1.1 hc.1.2).2.2
  have hh := (spline_correct (next_grid ht) hc.2).2.1
  rw [spline,splice_right (he.trans hh.symm) hs]

lemma after_drop (ht : c+2*(us.length:ℤ) = 193) (hc : check c us = true)
    {n : ℕ} (hn : n ≤ us.length) :
    let d := c + 2*(n:ℤ)
    check d (us.drop n) = true ∧
    ∀ x, knot d ≤ x → spline c us x = spline d (us.drop n) x := by
  induction n generalizing c us with
  | zero => simpa using hc
  | succ n ih =>
    cases us with
    | nil => simp at hn
    | cons u us =>
      have hc' := hc
      simp only [check,Bool.and_eq_true] at hc'
      have hn' : n ≤ us.length := Nat.le_of_succ_le_succ hn
      obtain ⟨hp,hr⟩ := ih (next_grid ht) hc'.2 hn'
      dsimp only
      rw [next_knot]
      exact ⟨hp,fun x hx => (remaining ht hc ((knot_add (c+2) n).trans hx)).trans (hr x hx)⟩

end Kpz.Profile.Painleve
