module

public import Monitored.Flow
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-!
# Finite independent bonds and a two-sample exploration

The unexplored coordinates can be exchanged with those of a fresh
sample, even when the set retained is random. Stability of the
retained set under this operation makes it a weight-preserving
involution. This is useful for a short-bond cluster with long
bonds still to be tested.
-/

@[expose] public section
noncomputable section

open Finset

namespace Monitored

def flag (P : Prop) : ℝ := by classical exact if P then 1 else 0

@[simp] theorem flag_true {P : Prop} (h : P) : flag P = 1 := by simp [flag, h]
@[simp] theorem flag_false {P : Prop} (h : ¬ P) : flag P = 0 := by simp [flag, h]
theorem flag_nonneg (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num
theorem flag_le (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> norm_num
theorem flag_sq (P : Prop) : flag P ^ 2 = flag P := by unfold flag; split <;> norm_num
theorem flag_and (P Q : Prop) : flag (P ∧ Q) = flag P * flag Q := by
  by_cases h : P
  · rw [flag_true h, one_mul, and_iff_right h]
  · rw [flag_false h, zero_mul, flag_false (fun e => h e.1)]

structure Bonds (E : Type*) where
  p : E → ℝ
  nonneg : ∀ e, 0 ≤ p e
  le_one : ∀ e, p e ≤ 1

namespace Bonds

variable {E : Type*} (P : Bonds E)

abbrev Sample (E : Type*) := E → Bool

def factor (e : E) (b : Bool) := if b then P.p e else 1 - P.p e

variable [Fintype E]

def weight (x : Sample E) := ∏ e, P.factor e (x e)

theorem weight_nonneg (x : Sample E) : 0 ≤ P.weight x := by
  refine prod_nonneg fun e _ => ?_
  unfold factor
  split
  · exact P.nonneg _
  · exact sub_nonneg.mpr (P.le_one _)

variable [DecidableEq E]

def avg (f : Sample E → ℝ) : ℝ := ∑ x, P.weight x * f x

def prob (F : Sample E → Prop) : ℝ := P.avg fun x => flag (F x)

theorem normalized : ∑ x, P.weight x = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (κ := fun _ => Bool) P.factor]
  simp [factor]

theorem marginal (e : E) : P.prob (fun x => x e = true) = P.p e := by
  let g (j : E) (b : Bool) := if j = e then P.factor j b * flag (b = true) else P.factor j b
  have h (x : Sample E) :
      P.weight x * flag (x e = true) = ∏ j, g j (x j) := by
    have h₁ (j : E) : g j (x j) =
        P.factor j (x j) * (if j = e then flag (x j = true) else 1) := by
      by_cases hj : j = e <;> simp [g, hj]
    simp only [h₁, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
    rfl
  unfold prob avg
  simp_rw [h]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) g, prod_eq_single e]
  · simp [g, factor, flag]
  · intro j _ hj
    simp [g, factor, hj]
  · simp

theorem avg_mono {f g : Sample E → ℝ} (h : ∀ x, f x ≤ g x) : P.avg f ≤ P.avg g :=
  sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _) (P.weight_nonneg _)

theorem avg_nonneg {f : Sample E → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ P.avg f :=
  sum_nonneg fun _ _ => mul_nonneg (P.weight_nonneg _) (h _)

@[simp]
theorem avg_const (a : ℝ) : P.avg (fun _ => a) = a := by
  rw [avg, ← sum_mul, normalized, one_mul]

theorem avg_add (f g : Sample E → ℝ) :
    P.avg (fun x => f x + g x) = P.avg f + P.avg g := by
  simp [avg, mul_add, sum_add_distrib]

theorem avg_sub (f g : Sample E → ℝ) :
    P.avg (fun x => f x - g x) = P.avg f - P.avg g := by
  simp [avg, mul_sub, sum_sub_distrib]

theorem avg_mul_const (f : Sample E → ℝ) (c : ℝ) :
    P.avg (fun x => f x * c) = P.avg f * c := by simp [avg, sum_mul, mul_assoc]

theorem avg_const_mul (c : ℝ) (f : Sample E → ℝ) :
    P.avg (fun x => c * f x) = c * P.avg f := by
  simp [avg, mul_sum, mul_left_comm]

theorem avg_sum {I : Type*} [Fintype I] (f : I → Sample E → ℝ) :
    P.avg (fun x => ∑ i, f i x) = ∑ i, P.avg (f i) := by
  simp only [avg, mul_sum]
  exact sum_comm

theorem prob_nonneg (F : Sample E → Prop) : 0 ≤ P.prob F := P.avg_nonneg fun _ => flag_nonneg _

theorem prob_le_one (F : Sample E → Prop) : P.prob F ≤ 1 :=
  (P.avg_mono (g := fun _ => 1) (fun _ => flag_le _)).trans_eq (P.avg_const _)

theorem prob_mono {F G : Sample E → Prop} (h : ∀ x, F x → G x) :
    P.prob F ≤ P.prob G := by
  apply P.avg_mono
  intro x
  by_cases h' : F x
  · rw [flag_true h', flag_true (h x h')]
  · rw [flag_false h']
    apply flag_nonneg

theorem prob_union_le {I : Type*} [Fintype I] (F : I → Sample E → Prop) :
    P.prob (fun x => ∃ i, F i x) ≤ ∑ i, P.prob (F i) := by
  unfold prob
  rw [← P.avg_sum]
  apply P.avg_mono
  intro x
  by_cases hx : ∃ i, F i x
  · rw [flag_true hx]
    obtain ⟨i, hi⟩ := hx
    exact (flag_true hi).symm.trans_le
      (single_le_sum (f := fun j => flag (F j x)) (fun j _ => flag_nonneg _) (mem_univ _))
  · rw [flag_false hx]
    exact sum_nonneg fun _ _ => flag_nonneg _

/-- Retain those coordinates included in S, replacing the rest. -/
def keep (S : E → Prop) (x y : Sample E) : Sample E := by
  classical
  exact fun e => if S e then x e else y e

omit [Fintype E] [DecidableEq E] in
theorem keep_of {S : E → Prop} (x y : Sample E) {e : E} (h : S e) :
    keep S x y e = x e := ite_eq_left h

omit [Fintype E] [DecidableEq E] in
theorem keep_of_not {S : E → Prop} (x y : Sample E) {e : E} (h : ¬S e) :
    keep S x y e = y e := ite_eq_right h

abbrev refresh (S : Sample E → E → Prop) (z : Sample E × Sample E) : Sample E × Sample E :=
  (keep (S z.1) z.1 z.2, keep (S z.1) z.2 z.1)

omit [Fintype E] [DecidableEq E] in
theorem refresh_twice {S : Sample E → E → Prop}
    (stable : ∀ x y, S (keep (S x) x y) = S x) : Function.Involutive (refresh S) := by
  rintro ⟨x, y⟩
  ext e <;> by_cases h : S x e <;>
    simp only [stable, keep_of, keep_of_not, h, not_false_eq_true]

omit [DecidableEq E] in
theorem weight_refresh (S : Sample E → E → Prop) (z : Sample E × Sample E) :
    P.weight (refresh S z).1 * P.weight (refresh S z).2 =
      P.weight z.1 * P.weight z.2 := by
  simp only [weight, ← prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  by_cases h : S z.1 e <;> simp [keep, h, mul_comm]

theorem double_avg (f : Sample E × Sample E → ℝ) :
    P.avg (fun x => P.avg (fun y => f (x,y))) =
      ∑ z, (P.weight z.1 * P.weight z.2) * f z := by
  simp [avg, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem refresh_avg {S : Sample E → E → Prop}
    (stable : ∀ x y, S (keep (S x) x y) = S x) (f : Sample E × Sample E → ℝ) :
    P.avg (fun x => P.avg (fun y => f (refresh S (x,y)))) =
      P.avg (fun x => P.avg (fun y => f (x,y))) := by
  rw [P.double_avg (fun z => f (refresh S z)), P.double_avg f]
  refine Fintype.sum_bijective _ (refresh_twice stable).bijective _ _ fun z => ?_
  rw [P.weight_refresh]

/-- A two-sample bound. S is allowed to depend on the first sample. -/
theorem refresh_union {L : Type*} [Fintype L] {S : Sample E → E → Prop}
    (stable : ∀ x y, S (keep (S x) x y) = S x)
    (A : Sample E → Prop) (B C : L → Sample E → Prop)
    (h : ∀ x y, A x → ∃ i, B i (keep (S x) x y) ∧ C i (keep (S x) y x)) :
    P.prob A ≤ ∑ i, P.prob (B i) * P.prob (C i) := by
  let f (z : Sample E × Sample E) := ∑ i, flag (B i z.1) * flag (C i z.2)
  have h₁ : P.prob A ≤ P.avg (fun x => P.avg (fun y => f (refresh S (x,y)))) := by
    apply P.avg_mono
    intro x
    rw [← P.avg_const (flag (A x))]
    apply P.avg_mono
    intro y
    unfold f
    have hnn (i : L) : 0 ≤ flag (B i (refresh S (x,y)).1) * flag (C i (refresh S (x,y)).2) :=
      mul_nonneg (flag_nonneg _) (flag_nonneg _)
    by_cases ha : A x
    · obtain ⟨i, hi, hj⟩ := h x y ha
      refine le_trans ?_ (single_le_sum (fun i _ => hnn i) (mem_univ i))
      simp [flag_true hi, flag_true hj, flag_true ha]
    · rw [flag_false ha]
      exact sum_nonneg fun i _ => hnn _
  rw [P.refresh_avg stable f] at h₁
  apply h₁.trans_eq
  simp only [f, avg_sum, avg_const_mul, avg_mul_const, prob]

theorem independent_bit (e : E) (f : Sample E → ℝ)
    (h : ∀ x y : Sample E, (∀ j, j ≠ e → x j = y j) → f x = f y) :
    P.avg (fun x => f x * flag (x e = true)) = P.avg f * P.p e := by
  let S := fun _ : Sample E => fun j => j ≠ e
  have he := P.refresh_avg (S := S) (fun _ _ => rfl)
    (fun z => f z.1 * flag (z.2 e = true))
  have hf (x y : Sample E) : f (keep (S x) x y) = f x :=
    h _ _ (fun _ hj => keep_of _ _ hj)
  have hb (x y : Sample E) : keep (S x) y x e = x e :=
    keep_of_not _ _ (by simp [S])
  simp only [hf, hb, avg_const, avg_const_mul, avg_mul_const] at he
  rw [he]
  exact congrArg (P.avg f * ·) (P.marginal e)

end Bonds
end Monitored
