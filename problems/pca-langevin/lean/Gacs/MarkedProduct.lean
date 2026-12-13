import Gacs.MarkedCost

/-!
# Joint count estimates on a record

For disjoint test groups the other factors in a product are invariant
under each generator. A mark changes a single factor, even if several
errors have just been read simultaneously.
-/

noncomputable section
open Finset Real

namespace Gacs.Detection

variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]

namespace Generator

variable (g : Generator X)

def change (γ r : ℝ) (q v : X → ℝ) (x : X) :=
  marked γ g.h r (q x)*(v x)^2 + 2*price γ g.h r (q x)*v x*g.act v x

theorem one {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) (hu : r ≤ 1) (hh : g.h^2 ≤ 1)
    {q b : X → ℝ} (hq : ∀ x, 0 ≤ q x) (hb : g.Preserves b) (hn : ∀ x, 0 ≤ b x)
    (v : X → ℝ) :
    ∑ x, b x * g.change γ r q v x ≤
      9 * ∑ x, b x * price γ g.h r (q x) * v x ^ 2 := by
  let c := 2*(8*g.h^2/γ)*(1-log r)
  let a := 8/(γ*r)
  have aux (x : X) :
      b x * g.change γ r q v x ≤
        9*(b x * price γ g.h r (q x) * v x ^ 2) +
        c*(b x * v x * g.act v x) +
        a*(b x * g.act v x ^ 2 - g.h^2 * (b x * v x ^ 2)) := by
    have first := mul_le_mul_of_nonneg_left
      (current hγ hr hu (v x) (g.act v x) (q x)) (hn x)
    have second := mul_le_mul_of_nonneg_right
      (cancellation hγ hr hu hh (hq x)) (mul_nonneg (hn x) (sq_nonneg (v x)))
    unfold change price c a
    unfold price at second
    linarith only [first,second]
  have hall := Finset.sum_le_sum (s := univ) fun x _ => aux x
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    g.cancel hb, sum_sub_distrib, ← mul_sum, mul_zero, add_zero] at hall
  exact hall.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (by unfold a; positivity) (sub_nonpos.mpr (g.weighted_norm hb hn v))))

end Generator

/-- A vector at a cut with the counts defined on its basis labels. -/
structure Cut (I X : Type*) [Fintype X] where
  g : I → Generator X
  r : I → ℝ
  q : I → X → ℝ
  v : X → ℝ
  pos : ∀ i, 0 < r i
  le_one : ∀ i, r i ≤ 1
  strength : ∀ i, (g i).h ^ 2 ≤ 1
  count_nn : ∀ i x, 0 ≤ q i x
  outside : ∀ i j, i ≠ j → (g i).Preserves (q j)

namespace Cut

variable (z : Cut I X)

def factor (γ : ℝ) (x : X) (i : I) := price γ (z.g i).h (z.r i) (z.q i x)

def value (γ : ℝ) := ∑ x, (∏ i, z.factor γ x i) * z.v x ^ 2

def rest (γ : ℝ) (i : I) (x : X) := ∏ j ∈ univ.erase i, z.factor γ x j

def rate (γ : ℝ) (S : Finset I) :=
  ∑ i ∈ S, ∑ x, z.rest γ i x * (z.g i).change γ (z.r i) (z.q i) z.v x

theorem joint {γ : ℝ} (hγ : 0 < γ) (S : Finset I) :
    z.rate γ S ≤ 9 * S.card * z.value γ := by
  have aux (i : I) :
      ∑ x, z.rest γ i x * (z.g i).change γ (z.r i) (z.q i) z.v x ≤ 9 * z.value γ := by
    have hb : (z.g i).Preserves (z.rest γ i) := by
      intro x y h
      unfold rest
      apply prod_congr rfl
      intro j hj
      unfold factor
      rw [z.outside i j (mem_erase.mp hj).1.symm x y h]
    have hn : ∀ x, 0 ≤ z.rest γ i x := fun x => prod_nonneg fun j _ =>
      (z.count_nn j x).trans (price_count hγ (z.pos j) (z.le_one j) (z.count_nn j x))
    refine ((z.g i).one hγ (z.pos i) (z.le_one i) (z.strength i) (z.count_nn i)
      hb hn z.v).trans_eq ?_
    unfold value
    congr 1
    apply sum_congr rfl
    intro x _
    congr 1
    exact prod_erase_mul _ _ (mem_univ i)
  refine (Finset.sum_le_sum (s := S) fun i _ => aux i).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]
  ring

omit [DecidableEq I] in
theorem terminal {γ : ℝ} (hγ : 0 < γ) :
    ∑ x, (∏ i, z.q i x) * z.v x ^ 2 ≤ z.value γ :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun i _ => z.count_nn i x) fun i _ =>
      price_count hγ (z.pos i) (z.le_one i) (z.count_nn i x)) (sq_nonneg _)

end Cut
end Gacs.Detection
