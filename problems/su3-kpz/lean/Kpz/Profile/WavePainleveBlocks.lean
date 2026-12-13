module

public import Kpz.Profile.WavePainleveTable

/-!
# Splitting a table into independently checkable parts

A part uses the next stored jet on its right, even when that jet
is the first entry in the next part.
-/

@[expose] public section

namespace Kpz.Profile.Painleve

def group (c : ℤ) : ℕ → List Seed → Bool
  | 0, _ => true
  | _+1, [] => true
  | n+1, u::us =>
    checkEquation c u (joint us) && checkRanges c (u.coefficients c (joint us)) &&
    group (c+2) n us

lemma group_full {c : ℤ} {n : ℕ} {us : List Seed} (h : group c n us = true)
    (ht : check (c + 2*(n:ℤ)) (us.drop n) = true) : check c us = true := by
  induction n generalizing c us with
  | zero => simpa using ht
  | succ n ih =>
    cases us with
    | nil => rfl
    | cons u us =>
      simp only [group,Bool.and_eq_true] at h
      simp only [check,Bool.and_eq_true]
      refine ⟨h.1,ih h.2 ?_⟩
      rw [show c+2+2*(n:ℤ) = c+2*((↑(n+1):ℤ)) by omega]
      exact ht

lemma group_shift {c : ℤ} {u n : ℕ} {us : List Seed}
    (h : group c n (us.drop u) = true)
    (ht : check (c + 2*(n:ℤ)) (us.drop (u+n)) = true) :
    check c (us.drop u) = true := by
  exact group_full h (by rw [List.drop_drop];exact ht)

end Kpz.Profile.Painleve
