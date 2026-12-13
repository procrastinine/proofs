module

public import Mbl.Counting.Round.Harmonic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Finite samples for successive choices of a basis

A sample records the possible outcomes and their positive weights.
Drawing conditionally on a previous outcome gives another finite
sample. Concavity of the truncated harmonic sum controls its conditional
mean even when the number of surviving dimensions is small.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.Round

open Finset

universe u

structure Sample where
  Ω : Type u
  [finite : Fintype Ω]
  prob : Ω → ℝ
  pos : ∀ i, 0 < prob i
  total : ∑ i, prob i = 1

attribute [instance] Sample.finite

namespace Sample

def constant : Sample.{u} where
  Ω := ULift.{u} Unit
  prob _ := 1
  pos _ := zero_lt_one
  total := by simp

variable {I : Type u} [Fintype I]

theorem supported {M : Type*} [AddCommMonoid M] {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (f : I → M) (hz : ∀ i, w i = 0 → f i = 0) :
    ∑ i : {i // 0 < w i}, f i.val = ∑ i, f i := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < w i) f
  rw [sum_eq_zero (s := univ (α := {i // ¬0 < w i})) (fun i _ =>
    hz i.val (le_antisymm (le_of_not_gt i.property) (hw i.val))),add_zero] at h
  exact h

/-- Sampling a nonnegative vector of total mass one discards all zero entries. -/
def ofProb (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) : Sample.{u} where
  Ω := {i // 0 < w i}
  prob i := w i.val
  pos i := i.property
  total := (supported hw w (fun _ h => h)).trans ht

variable (d : Sample.{u})

def mean (f : d.Ω → ℝ) := ∑ i, d.prob i * f i

@[simp] theorem mean_const (a : ℝ) : d.mean (fun _ => a) = a := by
  rw [mean,← sum_mul,d.total,one_mul]

theorem mono {f g : d.Ω → ℝ} (h : ∀ i, f i ≤ g i) : d.mean f ≤ d.mean g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (d.pos i).le

theorem mean_add (f g : d.Ω → ℝ) :
    d.mean (fun i => f i + g i) = d.mean f + d.mean g := by
  simp only [mean,mul_add,sum_add_distrib]

theorem mean_mul (a : ℝ) (f : d.Ω → ℝ) :
    d.mean (fun i => a * f i) = a * d.mean f := by
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem mean_div (a : ℝ) (f : d.Ω → ℝ) :
    d.mean (fun i => f i/a) = d.mean f / a := by
  simp only [mean,div_eq_mul_inv,sum_mul,mul_assoc]

theorem mean_sum {J : Type*} (s : Finset J) (f : J → d.Ω → ℝ) :
    d.mean (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, d.mean (f j) := by
  simp only [mean,mul_sum]
  exact sum_comm

theorem mean_le {a : ℝ} {f : d.Ω → ℝ} (h : ∀ i, f i ≤ a) : d.mean f ≤ a :=
  (d.mono h).trans_eq (d.mean_const a)

theorem exists_le (f : d.Ω → ℝ) : ∃ i, f i ≤ d.mean f := by
  by_contra! h
  have hs : (univ : Finset d.Ω).Nonempty := by
    by_contra! he
    have := d.total
    rw [he,sum_empty] at this
    exact zero_ne_one this
  have hl : d.mean (fun _ => d.mean f) < d.mean f :=
    sum_lt_sum_of_nonempty hs fun i _ => mul_lt_mul_of_pos_left (h i) (d.pos i)
  rw [d.mean_const] at hl
  exact lt_irrefl _ hl

/-- First draw i, then draw from the sample specified by i. -/
def followedBy (e : d.Ω → Sample.{u}) : Sample.{u} where
  Ω := Σ i, (e i).Ω
  prob p := d.prob p.1 * (e p.1).prob p.2
  pos p := mul_pos (d.pos p.1) ((e p.1).pos p.2)
  total := by
    rw [Fintype.sum_sigma]
    simp only [← mul_sum,Sample.total,mul_one]

theorem mean_followedBy (e : d.Ω → Sample.{u}) (f : ∀ i, (e i).Ω → ℝ) :
    (d.followedBy e).mean (fun p => f p.1 p.2) =
      d.mean (fun i => (e i).mean (f i)) := by
  change (∑ p : Σ i, (e i).Ω, d.prob p.1 * (e p.1).prob p.2 * f p.1 p.2) = _
  rw [Fintype.sum_sigma]
  simp only [mean,mul_sum,mul_assoc]

theorem mean_potential {f : d.Ω → ℝ} {a : ℝ} (h : d.mean f ≤ a) (m : ℕ) :
    d.mean (fun i => potential (f i) m) ≤ potential a m := by
  unfold potential
  rw [d.mean_sum]
  refine sum_le_sum fun j _ => ?_
  rw [d.mean_mul]
  refine mul_le_mul_of_nonneg_left (le_min (d.mean_le fun _ => min_le_left _ _) ?_) (by norm_num)
  refine (d.mono fun i => min_le_right 1 (f i /(j+1:ℝ))).trans ?_
  rw [d.mean_div]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- The averaging step for simultaneous rounding. At dimension j+1,
the expected impurity is at most twice the mean residual leakage
divided by j+1. It suffices that this leakage never grows in mean.
The same sample can be used for every choice of bins. -/
theorem rounding {a : ℝ} {m : ℕ} (ha : 0 ≤ a) (hm : 0 < m) (hu : a ≤ m)
    (cost leakage : ℕ → d.Ω → ℝ)
    (hb : ∀ j < m, d.mean (cost j) ≤ 2)
    (hc : ∀ j < m, d.mean (cost j) ≤ 2 * (d.mean (leakage j) / (j+1:ℝ)))
    (hl : ∀ j < m, d.mean (leakage j) ≤ a) :
    d.mean (fun i => (∑ j ∈ range m, cost j i) / m) ≤ 2*(a/m)*(1-Real.log (a/m)) := by
  rw [d.mean_div,d.mean_sum]
  refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)) (harmonic ha hm hu)
  unfold potential
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2),mul_one]
  exact le_min (hb j hj') ((hc j hj').trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (hl j hj') (by positivity)) (by norm_num)))

end Sample

end Mbl.Counting.Round
