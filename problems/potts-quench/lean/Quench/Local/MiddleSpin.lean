module

public import Quench.Local.InterchangePhase

/-!
# The spin conditioned on the endpoints of two bonds

The varying part is a rank-one flip together with two diagonal
energies. We calculate its entries and its row sums, treating coincident
endpoint colours separately.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.LocalQuench

open Matrix ComplexConjugate
namespace Swap

open Flip
variable {C : Type*} [DecidableEq C] [Fintype C] {a c : C}

def phase (z : ℂ) (i a : C) := if i = a then z else 1

/-- The middle-spin flip after conjugating away the outgoing phase. -/
def amplitude (z w : ℂ) (a c i : C) := conj (phase z i a) * phase w i c

def middle (z w : ℂ) (a c : C) : Matrix C C ℂ :=
  .of fun i j => amplitude z w a c i * conj (amplitude z w a c j) +
    energy (Fintype.card C) z * ind i a * ind j a +
    energy (Fintype.card C) w * ind i c * ind j c

omit [Fintype C] in
theorem amp_split (z w : ℂ) (h : a ≠ c) (i : C) :
    amplitude z w a c i = 1 + conj (z-1) * ind i a + (w-1) * ind i c := by
  by_cases hi : i = a
  · subst i; simp [amplitude, phase, ind, h]
  by_cases hj : i = c
  · subst i; simp [amplitude, phase, ind, hi]
  simp [amplitude, phase, ind, hi, hj]

omit [Fintype C] in
theorem amp_same (z w : ℂ) (a i : C) :
    amplitude z w a a i = 1 + (conj z * w - 1) * ind i a := by
  by_cases hi : i = a <;> simp [amplitude, phase, ind, hi]

omit [Fintype C] in
theorem conj_ind (i a : C) : conj (ind i a) = ind i a := by simp [ind, apply_ite]

theorem transpose_middle (z w : ℂ) (a c i j : C) :
    middle z w a c i j = middle w z c a j i := by
  simp only [middle, Matrix.of_apply, amplitude, map_mul, starRingEnd_self_apply]
  ring

theorem split_entry (z w : ℂ) (h : a ≠ c) (i j : C) :
    middle z w a c i j =
    1 + conj (z-1) * ind i a + (w-1) * ind i c +
    (z-1) * ind j a + conj (w-1) * ind j c +
    (Fintype.card C : ℂ) * (ind i a * ind j a + ind i c * ind j c) +
    conj (z-1) * conj (w-1) * ind i a * ind j c +
    (w-1) * (z-1) * ind i c * ind j a := by
  simp only [middle, Matrix.of_apply, amp_split z w h, map_add, map_one, map_mul,
    conj_ind, starRingEnd_self_apply, energy]
  ring

theorem same_entry (z w : ℂ) (a i j : C) :
    middle z w a a i j =
    1 + (conj z * w - 1) * ind i a + (z * conj w - 1) * ind j a +
    ((conj z * w - 1) * (z * conj w - 1) +
       energy (Fintype.card C) z + energy (Fintype.card C) w) * ind i a * ind j a := by
  simp only [middle, Matrix.of_apply, amp_same, map_add, map_one, map_mul,
    map_sub, conj_ind, starRingEnd_self_apply]
  ring

theorem split_row (z w : ℂ) (h : a ≠ c) (i : C) :
    ∑ j, middle z w a c i j =
      Fintype.card C + (z-1) + conj (w-1) +
      conj (L (Fintype.card C) z w) * ind i a + L (Fintype.card C) w z * ind i c := by
  simp only [split_entry z w h, mul_add, sum_add_distrib, ← mul_sum, sum_ind,
    sum_const, card_univ, nsmul_eq_mul, L, map_add, map_mul, map_natCast, map_sub, map_one]
  ring

theorem same_row {z w : ℂ} (hz : UnitPhase z) (hw : UnitPhase w) (a i : C) :
    ∑ j, middle z w a a i j =
      Fintype.card C + (z * conj w - 1) +
      (conj z + conj w) * L (Fintype.card C) w z * ind i a := by
  simp only [same_entry z w, sum_add_distrib, ← mul_sum, sum_ind, sum_const,
    card_univ, nsmul_eq_mul, L, energy, map_sub, map_one]
  unfold UnitPhase at *
  linear_combination ind i a * ((w * conj w - w) * hz +
    (-(Fintype.card C : ℂ) + 1 - z) * hw)
end Swap

end Quench.LocalQuench
end
