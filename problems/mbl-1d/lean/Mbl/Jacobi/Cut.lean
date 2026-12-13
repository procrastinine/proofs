module

public import Mbl.Jacobi.Resolvent

/-!
# A discrete Green identity at a cut

The two columns of a tridiagonal resolvent have a discrete Wronskian
which vanishes unless the cut separates their sources. This gives
the rank-one identities used to pass from derivatives of an entry to
the diagonal and neighboring entries of a commuting matrix. The
argument never cancels a hopping.
-/

@[expose] public section
noncomputable section

namespace Mbl.Jacobi.Green

variable {n : ℕ} {A : Chain n} {R : Type*} [CommRing R] [Algebra ℝ R]
    (P : Green A R) {i j k : ℕ}

local notation "ι" => algebraMap ℝ R

/-- Wronskian of the two columns with sources i,k across the cut at j. -/
def wronskian (i k j : ℕ) :=
  ι (A.t j) * (P.g i j * P.g (j+1) k - P.g i (j+1) * P.g j k)

private lemma step (i k : ℕ) (hj : 1 ≤ j) (hn : j ≤ n) :
    P.wronskian i k j - P.wronskian i k (j-1) =
      (if i = j then P.ε else 0) * P.g j k -
      P.g i j * (if j = k then P.ε else 0) := by
  rw [wronskian, wronskian, Nat.sub_add_cancel hj]
  linear_combination P.g j k * P.column i j hj hn - P.g i j * P.row j k hj hn

lemma wronskian_eq (hi : 1 ≤ i) (hk : 1 ≤ k) (hj : j ≤ n) :
    P.wronskian i k j =
      (if i ≤ j then P.ε * P.g i k else 0) - (if k ≤ j then P.ε * P.g i k else 0) := by
  induction j with
  | zero =>
    rw [wronskian, A.left, map_zero, zero_mul, ite_eq_right (by omega : ¬ i ≤ 0),
      ite_eq_right (by omega : ¬ k ≤ 0), sub_zero]
  | succ j ih =>
    have hh := P.step i k (Nat.succ_pos j) hj
    rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, ih (by omega)] at hh
    rw [sub_eq_iff_eq_add.mp hh]
    have h1 : (if i = j+1 then P.ε else 0) * P.g (j+1) k +
        (if i ≤ j then P.ε * P.g i k else 0) = (if i ≤ j+1 then P.ε * P.g i k else 0) := by
      by_cases h : i = j+1
      · subst i; simp
      · simp only [ite_eq_right h, zero_mul, zero_add]
        simp only [show i ≤ j ↔ i ≤ j+1 by omega]
    have h2 : P.g i (j+1) * (if j+1 = k then P.ε else 0) +
        (if k ≤ j then P.ε * P.g i k else 0) = (if k ≤ j+1 then P.ε * P.g i k else 0) := by
      by_cases h : j+1 = k
      · subst k; simp [mul_comm]
      · simp only [ite_eq_right h, mul_zero, zero_add]
        simp only [show k ≤ j ↔ k ≤ j+1 by omega]
    rw [← h1, ← h2]
    ring

lemma wronskian_across (hε : P.ε = 1) (hi : 1 ≤ i) (hij : i ≤ j) (hjk : j < k) (hn : j ≤ n) :
    P.wronskian i k j = P.g i k := by
  rw [P.wronskian_eq hi (by omega : 1 ≤ k) hn, ite_eq_left hij, ite_eq_right (not_le.mpr hjk),
    hε, one_mul, sub_zero]

/-- Two entries on successive subintervals can be combined at their common site. -/
lemma through (hε : P.ε = 1) (hi : 1 ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (hn : j ≤ n) :
    P.g i j * P.g j k = P.g i k * P.g j j := by
  rcases hjk.eq_or_lt with h | h
  · subst k; rfl
  have ha := P.wronskian_across hε hi hij h hn
  have hb := P.wronskian_across hε (hi.trans hij) le_rfl h hn
  have hc := P.wronskian_eq hi (hi.trans hij) hn
  rw [ite_eq_left hij, ite_eq_left le_rfl, sub_self] at hc
  rw [wronskian] at ha hb hc
  rw [P.symm (j+1) j] at hc
  linear_combination P.g j j * ha - P.g i j * hb - P.g j k * hc

/-- An analogous identity for a shared edge. -/
lemma across_edge (hε : P.ε = 1) (hi : 1 ≤ i) (hij : i ≤ j) (hjk : j < k) (hn : j ≤ n) :
    P.g i (j+1) * P.g j k = P.g i k * P.g j (j+1) := by
  have ha := P.wronskian_across hε hi hij (Nat.lt_succ_self j) hn
  have hb := P.wronskian_across hε hi hij hjk hn
  have hc := P.wronskian_eq (Nat.succ_pos j) (by omega : 1 ≤ k) hn
  rw [ite_eq_right (by omega : ¬j+1 ≤ j), ite_eq_right (not_le.mpr hjk), sub_zero] at hc
  rw [wronskian] at ha hb hc
  rw [P.symm (j+1) j] at hc
  linear_combination -P.g j k * ha + P.g j (j+1) * hb - P.g i j * hc

end Mbl.Jacobi.Green
