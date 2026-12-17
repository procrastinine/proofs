import Kpz.Yangian.BoundaryTerms

/-!
# Comparing an interval to its translate by one site

Place the derivative on the first and on the last n+1 sites of an
interval of n+2 sites. Subtraction cancels every bulk term except
terms with a single spin at an endpoint. The cost of subtraction is
at most a factor of four in the squared norm.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.Setting Kpz.Rows Kpz.CurrentBound

namespace Kpz.Yangian

variable {d n : ℕ} [NeZero d]

abbrev extendLeft (X : ChainOp d n) : ChainOp d (n+1) := padL d 0 (n+1) 0 n X
abbrev extendRight (X : ChainOp d n) : ChainOp d (n+1) := padL d 0 (n+1) 1 n X

lemma pad_cast (x : Fin n) (A : One d) : extendLeft (loc x A) = loc x.castSucc A :=
  padL_loc (by omega) 0 x x.castSucc (by simp) _

lemma pad_succ (x : Fin n) (A : One d) : extendRight (loc x A) = loc x.succ A :=
  padL_loc (by omega) 0 x x.succ (by simp [Nat.add_comm]) _

omit [NeZero d] in
lemma before_ite (x : Fin n) (A : One d) :
    ∑ y ∈ Iio x, loc y A = ∑ y, if y < x then loc y A else 0 := by
  rw [← Finset.sum_filter, show univ.filter (· < x) = Iio x by ext; simp]

omit [NeZero d] in
lemma after_ite (x : Fin n) (A : One d) :
    ∑ y ∈ Ioi x, loc y A = ∑ y, if x < y then loc y A else 0 := by
  rw [← Finset.sum_filter, show univ.filter (x < ·) = Ioi x by ext; simp]

lemma cast_before (x : Fin n) (A : One d) :
    ∑ y ∈ Iio x.castSucc, loc y A = extendLeft (∑ y ∈ Iio x, loc y A) := by
  rw [before_ite, Fin.sum_univ_castSucc, before_ite,
    ite_eq_right (not_lt.mpr (Fin.le_last _)), add_zero]
  simp [extendLeft, map_sum, ← pad_cast, apply_ite]

lemma cast_after (x : Fin n) (A : One d) :
    ∑ y ∈ Ioi x.castSucc, loc y A = extendLeft (∑ y ∈ Ioi x, loc y A) + loc (Fin.last n) A := by
  rw [after_ite, Fin.sum_univ_castSucc, after_ite]
  simp [extendLeft, map_sum, ← pad_cast, apply_ite]

lemma succ_before (x : Fin n) (A : One d) :
    ∑ y ∈ Iio x.succ, loc y A = loc 0 A + extendRight (∑ y ∈ Iio x, loc y A) := by
  rw [before_ite, Fin.sum_univ_succ, before_ite]
  simp [extendRight, map_sum, ← pad_succ, apply_ite]

lemma succ_after (x : Fin n) (A : One d) :
    ∑ y ∈ Ioi x.succ, loc y A = extendRight (∑ y ∈ Ioi x, loc y A) := by
  rw [after_ite, Fin.sum_univ_succ, after_ite]
  simp [extendRight, map_sum, ← pad_succ, apply_ite]

private lemma left_cancel_term {M : Type*} [AddCommGroup M] (x y z w : M) :
    x + y + z = x + y + (z+w) - w := by abel

private lemma right_cancel_term {M : Type*} [AddCommGroup M] (x y z w : M) :
    x + y + z = x + (w+y) + z - w := by abel

lemma extend_left_term (h : Two d) (A B : One d) (j : Fin n) :
    extendLeft (bondTerm h A B j) =
      bondTerm h A B j.castSucc - place j.castSucc (leak h A) * loc (Fin.last (n+1)) B := by
  have he : j.castSucc.succ = j.succ.castSucc := rfl
  have hp (X : Two d) : extendLeft (place j X) = place j.castSucc X :=
    pad_place (by omega) j j.castSucc (by simp) _
  simp only [extendLeft] at hp
  simp only [bondTerm, extendLeft, map_add, padL_mul (show 0+(n+1) ≤ n+2 by omega), hp,
    he, cast_before, cast_after, mul_add]
  exact left_cancel_term _ _ _ _

lemma extend_right_term (h : Two d) (A B : One d) (j : Fin n) :
    extendRight (bondTerm h A B j) =
      bondTerm h A B j.succ - loc 0 A * place j.succ (leak h B) := by
  have he : j.succ.castSucc = j.castSucc.succ := rfl
  have hp (X : Two d) : extendRight (place j X) = place j.succ X :=
    pad_place (by omega) j j.succ (by simp [Nat.add_comm]) _
  simp only [extendRight] at hp
  simp only [bondTerm, extendRight, map_add, padL_mul (show 1+(n+1) ≤ n+2 by omega), hp,
    he, succ_before, succ_after, add_mul]
  exact right_cancel_term _ _ _ _

def shiftedTerm (h : Two d) (A B : One d) (n : ℕ) : ChainOp d (n+2) :=
  bondTerm h A B 0 - bondTerm h A B (Fin.last n) +
    ∑ j : Fin n, (loc 0 A * place j.succ (leak h B) -
      place j.castSucc (leak h A) * loc (Fin.last (n+1)) B)

lemma shift_sum (h : Two d) (A B : One d) (n : ℕ) :
    extendLeft (∑ j : Fin n, bondTerm h A B j) - extendRight (∑ j : Fin n, bondTerm h A B j) =
    shiftedTerm h A B n := by
  rw [extendLeft, extendRight, map_sum, map_sum, ← Finset.sum_sub_distrib]
  have he (j : Fin n) :
      extendLeft (bondTerm h A B j) - extendRight (bondTerm h A B j) =
      (bondTerm h A B j.castSucc - bondTerm h A B j.succ) +
      (loc 0 A * place j.succ (leak h B) -
      place j.castSucc (leak h A) * loc (Fin.last (n+1)) B) := by
    rw [extend_left_term, extend_right_term]
    abel
  rw [Finset.sum_congr rfl (fun j _ => he j), Finset.sum_add_distrib, spin_telescope
    (fun j => bondTerm h A B j)]
  rfl

variable {N : ℕ} {G : LieAlg N} (V : Rep G (Fin d)) (η : Bond d)

def shifted (A : One d) (n : ℕ) : ChainOp d (n+2) :=
  extendLeft (response V η A (n+1)) - extendRight (response V η A (n+1))

lemma ms_shifted (A : One d) (n : ℕ) :
    ms (shifted V η A n) ≤ 4 * size V η A (n+1) := by
  rw [shifted]
  apply le_trans (ms_sub_le _ _)
  rw [extendLeft, extendRight, ms_pad (by omega), ms_pad (by omega), size]
  apply le_of_eq
  ring

variable {η} {h : Two d}

lemma shifted_eq (he : η.h = toCfg h) (A : One d) (n : ℕ) :
    shifted V η A n = ∑ a, shiftedTerm h (adM (V.T a) A) (V.T a) n := by
  rw [shifted, response_terms V he, extendLeft, extendRight, map_sum, map_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => shift_sum h _ _ _

end Kpz.Yangian
