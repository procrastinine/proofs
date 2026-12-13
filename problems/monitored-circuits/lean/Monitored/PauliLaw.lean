module

public import Monitored.PauliUpdate

/-!
# The two fourth moments for uniform nonidentity axes
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped ComplexConjugate Matrix

namespace Monitored.Pauli

variable {I P : Type} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]
    [AddCommGroup P] (A : Frame I P)

abbrev dim (I : Type) [Fintype I] := (Fintype.card I : ℝ)

def axes {P : Type} [Fintype P] [DecidableEq P] [Zero P] (f : P → ℝ) :=
  (∑ p ∈ univ.erase 0, f p) / ((Fintype.card P : ℝ) - 1)

include A in
theorem Frame.axes_sum (f : P → ℝ) :
    axes f = ((∑ p, f p) - f 0) / (dim I ^ 2 - 1) := by
  rw [axes, ← sum_erase_add univ f (mem_univ 0), add_sub_cancel_right, A.size]
  simp [dim]

theorem Frame.all_pure (v : Ket I) :
    ∑ _p : P, ∑ q, A.coord v q ^ 4 = dim I ^ 2 * A.fourth v := by
  simp [fourth, A.size, dim]

theorem Frame.measured_total (v : Ket I) :
    ∑ p, (A.fourth (A.plus p v) + A.fourth (A.minus p v))/2 =
      (dim I ^ 2 + 3*dim I) * A.fourth v + 4 * dim I ^ 2 * weight v ^ 4 := by
  have expand (a b s : ℝ) :
      (1+s)*(a+3*b) = a + s*a + 3*(b+s*b) := by ring
  simp only [A.measure_axis, expand, sum_add_distrib, ← Finset.mul_sum]
  rw [A.all_pure, A.pure_signed, A.mixed, A.mixed_signed]
  unfold dim
  ring

theorem Frame.rotated_total (u : Angle) (v : Ket I) :
    ∑ p, (A.fourth (A.left p u v) + A.fourth (A.right p u v))/2 =
      dim I ^ 2 * A.fourth v + u.mix *
      (4 * dim I ^ 2 * weight v ^ 4 - dim I * (dim I+3) * A.fourth v) := by
  have expand (a b s : ℝ) :
      (1-s)*(3*b-a) = 3*(b-s*b) - (a-s*a) := by ring
  simp only [A.rotate_axis, expand, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum]
  rw [A.all_pure, A.mixed, A.mixed_signed, A.pure_signed]
  unfold dim
  ring

theorem Frame.zero_measure (v : Ket I) :
    (A.fourth (A.plus 0 v) + A.fourth (A.minus 0 v))/2 = 8 * A.fourth v := by
  rw [A.measure_axis, fourth, Finset.mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [A.trivial, zero_add]
  ring

theorem Frame.zero_rotation (v : Ket I) (u : Angle) :
    (A.fourth (A.left 0 u v) + A.fourth (A.right 0 u v))/2 = A.fourth v := by
  rw [A.rotate_axis]
  simp [A.trivial, fourth]

theorem Frame.measure_m (v : Ket I) :
    axes (fun p => (A.stat (A.plus p v) + A.stat (A.minus p v))/2) =
    (4*dim I * weight v ^ 4 + (dim I ^ 2+3*dim I-8)*A.stat v)/(dim I ^ 2 - 1) := by
  simp only [stat, ← add_div, div_right_comm _ (Fintype.card I : ℝ) 2, A.axes_sum,
    ← Finset.sum_div, A.measured_total, A.zero_measure]
  unfold dim
  by_cases h : (Fintype.card I : ℝ) = 0
  · simp [h]
  field_simp
  ring

theorem Frame.rotate_m (v : Ket I) (u : Angle) :
    axes (fun p => (A.stat (A.left p u v) + A.stat (A.right p u v))/2) =
    ((dim I ^ 2-1-u.mix*dim I*(dim I+3))*A.stat v +
      4*u.mix*dim I * weight v ^ 4)/(dim I ^ 2 - 1) := by
  simp only [stat, ← add_div, div_right_comm _ (Fintype.card I : ℝ) 2, A.axes_sum,
    ← Finset.sum_div, A.rotated_total, A.zero_rotation]
  unfold dim
  by_cases h : (Fintype.card I : ℝ) = 0
  · simp [h]
  field_simp
  ring

variable [Nonempty I]

theorem Frame.scaled_stat (v : Ket I) : dim I * A.stat v = A.fourth v := by
  have h : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [stat, dim, mul_div_cancel₀ _ h]

theorem Frame.measure_a (v : Ket I) :
    axes (fun p => (weight (A.plus p v)^4 + weight (A.minus p v)^4)/2) =
    ((dim I ^ 2-1+6*(dim I-1)-1)*weight v ^ 4 + dim I*A.stat v)/(dim I ^ 2 - 1) := by
  have h (p : P) : (weight (A.plus p v)^4 + weight (A.minus p v)^4)/2 =
      weight v ^ 4 + (6*weight v ^ 2)*A.coord v p ^ 2 + A.coord v p ^ 4 := by
    rw [(A.sign_weight p v).1, (A.sign_weight p v).2]
    ring
  simp only [A.axes_sum, h, sum_add_distrib, ← Finset.mul_sum, A.squares, A.coord_zero,
    sum_const, card_univ, nsmul_eq_mul, A.size, Nat.cast_pow, A.scaled_stat, fourth, dim]
  ring

theorem Frame.increment_four (v : Ket I) :
    axes (fun p => ((weight (A.plus p v)-weight v)^4 + (weight (A.minus p v)-weight v)^4)/2) =
      (dim I*A.stat v - weight v ^ 4)/(dim I ^ 2 - 1) := by
  have h (p : P) : ((weight (A.plus p v)-weight v)^4 +
       (weight (A.minus p v)-weight v)^4)/2 = A.coord v p ^ 4 := by
    rw [(A.sign_weight p v).1, (A.sign_weight p v).2]
    ring
  simp only [A.axes_sum, h, A.coord_zero, A.scaled_stat, fourth]

end Monitored.Pauli
