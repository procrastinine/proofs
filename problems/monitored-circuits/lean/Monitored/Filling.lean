module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Frequency of usable annuli

The weight is the subprobability of an arm event on an enlarged space.
A defective rim may prevent a join. No product structure of this
subprobability, or even of the defects, is required.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Winding

variable {Ω ι : Type*} [Fintype Ω]

/-- Tests which see every block except the one being filled. -/
def Outside (s d : ι → Ω → ℝ) (i : ι) (u : Ω → ℝ) : Prop :=
  ∀ x y, (∀ j, j ≠ i → s j x = s j y ∧ d j x = d j y) → u x = u y

/-- `s` records successful joins and `d` defective rims.
The first estimate is obtained by filling the annulus between two
separated landing lists. The last one is a joint upper bound. -/
structure Estimates (w : Ω → ℝ) (s d : ι → Ω → ℝ) (b ε : ℝ) : Prop where
  weight (x) : 0 ≤ w x
  success (i x) : s i x ∈ Set.Icc (0 : ℝ) 1
  defect (i x) : d i x ∈ Set.Icc (0 : ℝ) 1
  cost : b ∈ Set.Icc (0 : ℝ) 1
  rare : 0 ≤ ε
  join (i : ι) (u : Ω → ℝ) : (∀ x, 0 ≤ u x) → Outside s d i u →
    b * ∑ x, w x * u x * (1 - d i x) ≤ ∑ x, w x * u x * s i x
  joint (I : Finset ι) :
    ∑ x, w x * ∏ i ∈ I, d i x ≤ ε ^ I.card * ∑ x, w x

namespace Estimates

variable {w : Ω → ℝ} {s d : ι → Ω → ℝ} {b ε : ℝ} (h : Estimates w s d b ε)

def first (s d : ι → Ω → ℝ) (b : ℝ) (i : ι) (x : Ω) :=
  1 - (s i x + b * d i x) / 4

def second (d : ι → Ω → ℝ) (b : ℝ) (i : ι) (x : Ω) := b * d i x + 1

include h

lemma first_nn (i : ι) (x : Ω) : 0 ≤ first s d b i x := by
  have hh := (mul_le_of_le_one_left (h.defect i x).1 h.cost.2).trans (h.defect i x).2
  unfold first
  linarith [(h.success i x).2]

lemma second_nn (i : ι) (x : Ω) : 0 ≤ second d b i x :=
  add_nonneg (mul_nonneg h.cost.1 (h.defect i x).1) zero_le_one

lemma multiplier_nn (i : ι) (x : Ω) : 0 ≤ 1 - s i x / 2 := by
  linarith [(h.success i x).2]

lemma expansion (i : ι) (x : Ω) :
    (1 - s i x / 2)^2 ≤ first s d b i x * second d b i x := by
  have hc : 0 ≤ b * d i x := mul_nonneg h.cost.1 (h.defect i x).1
  have hd := (mul_le_of_le_one_left (h.defect i x).1 h.cost.2).trans (h.defect i x).2
  have hs := (h.success i x).2
  unfold first second
  linarith only [mul_nonneg (h.success i x).1 (show 0 ≤ 3 - s i x by linarith),
    mul_nonneg hc (show 0 ≤ 3 - s i x - b * d i x by linarith)]

lemma first_bound (I : Finset ι) :
    ∑ x, w x * ∏ i ∈ I, first s d b i x ≤
    (1 - b/4)^I.card * ∑ x, w x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    let u (x : Ω) := ∏ j ∈ I, first s d b j x
    have hu (x) : 0 ≤ u x := prod_nonneg fun j _ => h.first_nn j x
    have hv : Outside s d i u := by
      intro x y hxy
      apply prod_congr rfl
      intro j hj
      obtain ⟨h₁,h₂⟩ := hxy j (ne_of_mem_of_not_mem hj hi)
      simp [first,h₁,h₂]
    rw [card_insert_of_notMem hi,pow_succ',mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih
      (show 0 ≤ 1 - b/4 by linarith [h.cost.2]))
    have H := h.join i u hu hv
    calc
      _ = (1 - b/4) * (∑ x, w x * u x) +
          (b * (∑ x, w x * u x * (1 - d i x)) - (∑ x, w x * u x * s i x)) / 4 := by
        rw [mul_sum,mul_sum,← sum_sub_distrib,div_eq_mul_inv (∑ x, _) 4,sum_mul,← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        rw [prod_insert hi]
        change w x * (first s d b i x * u x) = _
        unfold first
        ring
      _ ≤ _ := add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr H)
        (by norm_num))

lemma second_bound (I : Finset ι) :
    ∑ x, w x * ∏ i ∈ I, second d b i x ≤
    (b * ε + 1)^I.card * ∑ x, w x := by
  unfold second
  simp_rw [prod_add_one,mul_sum]
  rw [sum_comm]
  have hh : (b * ε + 1)^I.card = ∏ _i ∈ I, (b * ε + 1) := (prod_const _).symm
  rw [← mul_sum,hh,prod_add_one,sum_mul]
  apply sum_le_sum
  intro t _
  simp_rw [prod_mul_distrib,prod_const, mul_left_comm (w _) (b ^ t.card),
    ← mul_sum]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.joint t) (pow_nonneg h.cost.1 _)

/-- A Laplace estimate even when blocks far apart are dependent. -/
theorem frequency (I : Finset ι) (he : ε ≤ 1/8) :
    ∑ x, w x * ∏ i ∈ I, (1 - s i x / 2) ≤
    (1 - b/16)^I.card * ∑ x, w x := by
  let f (x : Ω) := w x * ∏ i ∈ I, first s d b i x
  let g (x : Ω) := w x * ∏ i ∈ I, second d b i x
  have hf (x) : 0 ≤ f x :=
    mul_nonneg (h.weight x) (prod_nonneg fun i _ => h.first_nn i x)
  have hg (x) : 0 ≤ g x :=
    mul_nonneg (h.weight x) (prod_nonneg fun i _ => h.second_nn i x)
  have h₀ : 0 ≤ 1 - b/4 := by linarith [h.cost.2]
  have h₁ : 0 ≤ 1 - b/16 := by linarith [h.cost.2]
  have h₂ : (1 - b/4) * (b * ε + 1) ≤ (1 - b/16)^2 := by
    have hv := mul_le_mul_of_nonneg_left he h.cost.1
    have hu := mul_le_mul_of_nonneg_left (add_le_add_left hv 1) h₀
    linarith only [hu,sq_nonneg b]
  have hm := sum_nonneg (s := univ) (fun x _ => h.weight x)
  calc
    _ ≤ ∑ x, √(f x) * √(g x) := by
      apply sum_le_sum
      intro x _
      rw [← Real.sqrt_mul (hf x),Real.le_sqrt
        (mul_nonneg (h.weight x) (prod_nonneg fun i _ => h.multiplier_nn i x))
        (mul_nonneg (hf x) (hg x))]
      unfold f g
      rw [mul_pow, mul_mul_mul_comm (w x),← sq,← prod_mul_distrib,← prod_pow]
      exact mul_le_mul_of_nonneg_left
        (prod_le_prod₀ (fun i _ => sq_nonneg _) (fun i _ => h.expansion i x)) (sq_nonneg _)
    _ ≤ √(∑ x, f x) * √(∑ x, g x) := Real.sum_sqrt_mul_sqrt_le univ hf hg
    _ = √((∑ x, f x) * ∑ x, g x) := (Real.sqrt_mul
      (sum_nonneg (fun x _ => hf x)) _).symm
    _ ≤ √(((1 - b/4)^I.card * ∑ x, w x) * ((b * ε + 1)^I.card * ∑ x, w x)) :=
      Real.sqrt_le_sqrt (mul_le_mul (h.first_bound I) (h.second_bound I)
        (sum_nonneg fun x _ => hg x) (mul_nonneg (pow_nonneg h₀ _) hm))
    _ ≤ √(((1 - b/16)^I.card * ∑ x, w x)^2) := by
      apply Real.sqrt_le_sqrt
      rw [mul_mul_mul_comm,← sq, mul_pow,← mul_pow,← pow_mul,mul_comm I.card,pow_mul]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg h₀ (add_nonneg (mul_nonneg h.cost.1 h.rare)
          zero_le_one)) h₂ _) (sq_nonneg _)
    _ = _ := Real.sqrt_sq (mul_nonneg (pow_nonneg h₁ _) hm)

end Estimates

end Monitored.Winding
