module

public import Kpz.Profile.WavePainleveTaylor

/-!
# Combining checks over successive panels

Checking a part of the table always uses the first boundary value of
the next part. The proof splits the finite computations while retaining
exact continuity at all intermediate endpoints.
-/

@[expose] public section

namespace Kpz.Profile.Painleve

variable {b Y c : ℤ} {last : Six ℤ} {us : List Seed} {es : List Entry}
    {n m j k : ℕ}

lemma panels_join (h : panels b Y last c n us es = true)
    (ht : panels b Y last (c+2*(n:ℤ)) m (us.drop n) (es.drop n) = true) :
    panels b Y last c (n+m) us es = true := by
  induction n generalizing c us es with
  | zero => simpa using ht
  | succ n ih =>
    cases us with
    | nil => simp [panels] at h
    | cons u us =>
      cases es with
      | nil => simp [panels] at h
      | cons e es =>
        simp only [panels,Bool.and_eq_true] at h
        rw [Nat.succ_add,panels,Bool.and_eq_true]
        refine ⟨h.1,ih h.2 ?_⟩
        rw [show c+2+2*(n:ℤ) = c+2*((↑(n+1):ℤ)) by omega]
        exact ht

lemma panels_shift (h : panels b Y last c n (us.drop j) (es.drop k) = true)
    (ht : panels b Y last (c+2*(n:ℤ)) m (us.drop (j+n)) (es.drop (k+n)) = true) :
    panels b Y last c (n+m) (us.drop j) (es.drop k) = true := by
  exact panels_join h (by rw [List.drop_drop,List.drop_drop];exact ht)

end Kpz.Profile.Painleve
