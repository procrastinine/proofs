module

public import Quench.FK.Model

/-!
# The two effects of one new identification

Identifying a pair changes the edge law. It may also create a path in an
unchanged edge configuration. Keeping both contributions gives reciprocity
even at unit cluster weight, where the edge law is independent.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

variable {V E : Type*}

/-- The gain in connectivity at unchanged edges. -/
def joinGain (s : Setoid V) (a b : V × V) : ℝ :=
  linked (s ⊔ wire a) b - linked s b

theorem joinGain_nonneg (s : Setoid V) (a b : V × V) : 0 ≤ joinGain s a b :=
  sub_nonneg.mpr (linked_mono le_sup_left b)

theorem joinGain_formula (s : Setoid V) (a b : V × V) :
    joinGain s a b =
      if ¬s b.1 b.2 ∧ ((s b.1 a.1 ∧ s b.2 a.2) ∨ (s b.1 a.2 ∧ s b.2 a.1))
      then 1 else 0 := by
  unfold joinGain linked
  simp only [after_wire]
  by_cases h : s b.1 b.2
  · simp [h]
  · simp [h]

theorem joinGain_symm (s : Setoid V) (a b : V × V) :
    joinGain s a b = joinGain s b a := by
  by_cases ha : s a.1 a.2
  · have h : (s ⊔ wire b) a.1 a.2 := (show s ≤ s ⊔ wire b from le_sup_left) ha
    unfold joinGain
    rw [show s ⊔ wire a = s from sup_eq_left.mpr (wire_le.mpr ha)]
    simp [linked, ha, h]
  by_cases hb : s b.1 b.2
  · have h : (s ⊔ wire a) b.1 b.2 := (show s ≤ s ⊔ wire a from le_sup_left) hb
    unfold joinGain
    rw [show s ⊔ wire b = s from sup_eq_left.mpr (wire_le.mpr hb)]
    simp [linked, hb, h]
  rw [joinGain_formula, joinGain_formula]
  have h (x y : V) := @Setoid.comm' _ s x y
  simp only [ha, hb, not_false_eq_true, true_and, h b.1 a.1, h b.2 a.2,
    h b.1 a.2, h b.2 a.1, and_comm]

namespace Model

variable (P : Model V E) (r : Setoid V) (T : Finset E)

def factor (a : V × V) := 1 + (P.q - 1) * P.prob r T a

theorem factor_one (a : V × V) : 1 ≤ P.factor r T a :=
  le_add_of_nonneg_right (mul_nonneg P.qm_nonneg (P.prob_mem r T a).1)

theorem factor_pos (a : V × V) : 0 < P.factor r T a := one_pos.trans_le (P.factor_one r T a)

theorem factor_le (a : V × V) : P.factor r T a ≤ P.q := by
  have h := mul_le_of_le_one_right P.qm_nonneg (P.prob_mem r T a).2
  unfold factor
  linarith

variable [Finite V]

theorem merge_weight (a : V × V) (ω : Finset E) :
    P.q * P.weight (r ⊔ wire a) ω =
      P.weight r ω * (1 + (P.q - 1) * P.connect r a ω) := by
  let s := r ⊔ links P.ends ω
  unfold weight connect
  rw [sup_right_comm]
  by_cases h : s a.1 a.2
  · rw [sup_eq_left.mpr (wire_le.mpr h), show linked s a = 1 by simp [linked, h]]
    ring
  · rw [show linked s a = 0 by simp [linked, h], ← merge_components s a h, pow_succ]
    ring

theorem merge_total (a : V × V) (f : Finset E → ℝ) :
    P.q * P.total (r ⊔ wire a) T f =
      P.total r T f + (P.q - 1) * P.total r T (fun ω => P.connect r a ω * f ω) := by
  simp only [total, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  rw [← mul_assoc, merge_weight]
  ring

theorem merge_partition (a : V × V) :
    P.q * P.Z (r ⊔ wire a) T = P.Z r T * P.factor r T a := by
  unfold Z factor prob
  rw [merge_total]
  simp only [mul_one]
  change P.Z r T + _ = P.Z r T * _
  rw [mul_add, mul_one, mul_left_comm (P.Z r T) (P.q - 1), Z_mean]

theorem merge_mean (a : V × V) (f : Finset E → ℝ) :
    P.factor r T a * P.mean (r ⊔ wire a) T f =
      P.mean r T f + (P.q - 1) * P.mean r T (fun ω => P.connect r a ω * f ω) := by
  apply mul_left_cancel₀ (P.Z_pos r T).ne'
  rw [← mul_assoc, ← merge_partition, mul_assoc, Z_mean, merge_total,
    mul_add (P.Z r T), Z_mean, mul_left_comm (P.Z r T) (P.q - 1), Z_mean]

theorem merge_response (a : V × V) (f : Finset E → ℝ) :
    P.mean (r ⊔ wire a) T f - P.mean r T f =
      (P.q - 1) * P.cov r T (P.connect r a) f / P.factor r T a := by
  rw [eq_div_iff (P.factor_pos r T a).ne', mul_comm, mul_sub, merge_mean]
  unfold cov factor prob
  ring

theorem merge_gain (a b : V × V) :
    P.factor r T a * (P.prob (r ⊔ wire a) T b - P.prob r T b) =
      (P.q - 1) * P.cov r T (P.connect r a) (P.connect r b) +
      P.mean r T (fun ω => joinGain (r ⊔ links P.ends ω) a b) := by
  have he : (fun ω => P.connect r a ω * P.connect (r ⊔ wire a) b ω) =
      (fun ω => P.connect r a ω * P.connect r b ω) := by
    funext ω
    unfold connect
    rw [sup_right_comm]
    by_cases h : (r ⊔ links P.ends ω) a.1 a.2
    · rw [sup_eq_left.mpr (wire_le.mpr h)]
    · simp [linked, h]
  have hj : (fun ω => joinGain (r ⊔ links P.ends ω) a b) =
      (fun ω => P.connect (r ⊔ wire a) b ω - P.connect r b ω) := by
    funext ω
    unfold joinGain connect
    rw [sup_right_comm]
  unfold prob
  rw [mul_sub, merge_mean, he, hj, mean_sub]
  unfold cov factor prob
  ring

theorem reciprocity (a b : V × V) :
    (P.prob (r ⊔ wire a) T b - P.prob r T b) / P.factor r T b =
      (P.prob (r ⊔ wire b) T a - P.prob r T a) / P.factor r T a := by
  rw [div_eq_div_iff (P.factor_pos r T b).ne' (P.factor_pos r T a).ne',
    mul_comm _ (P.factor r T a), mul_comm _ (P.factor r T b), merge_gain, merge_gain,
    cov_comm, show (fun ω => joinGain (r ⊔ links P.ends ω) a b) =
      (fun ω => joinGain (r ⊔ links P.ends ω) b a) from funext fun _ => joinGain_symm _ _ _]

end Model

end Quench.FK
