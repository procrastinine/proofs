module

public import Quench.Potts.ArcProduct
public import Quench.Potts.Marks.SquareModes

/-!
# Comparison of the spectral factors on two arcs

The retained power of the largest root is paid by one heat trace
and one square transfer trace. Their duration can be chosen to be
any fixed fraction of the full period.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.RowSpectrum

open Real Arc

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n d m k h : ℕ} {l t u : ℝ} {P : Bulk l}
  (S : RowSpectrum C n) (D : Calibrated C P)

local notation "X" => (Fin n → C)
local notation "Ω" => ringVacuum C n

def cold (l : ℝ) (m : ℕ) (i : X) := (S.line i).square Ω l ^ m
def hot (l t : ℝ) (i : X) := exp (-(t * (S.line i).gap Ω l))
def both (l : ℝ) (h : ℕ) (i : X) := S.cold l h i + S.hot l h i
def larger (l : ℝ) (i : X) := max ((S.line i).square Ω l) (exp (-(S.line i).gap Ω l))

theorem cold_nonneg (l : ℝ) (m : ℕ) (i : X) : 0 ≤ S.cold l m i :=
  pow_nonneg ((S.line i).square_nonneg _ _) _

theorem both_nonneg (l : ℝ) (m : ℕ) (i : X) : 0 ≤ S.both l m i :=
  add_nonneg (S.cold_nonneg _ _ _) (exp_pos _).le

theorem both_sum (l : ℝ) (h : ℕ) :
    ∑ i, S.both l h i =
      S.squareSize l h + ∑ i, exp (-(h*(S.line i).gap Ω l)) := by
  simp only [both,sum_add_distrib,squareSize,cold,hot]

theorem larger_pos (l : ℝ) (i : X) : 0 < S.larger l i :=
  (exp_pos _).trans_le (le_max_right _ _)

theorem larger_power (l : ℝ) (h : ℕ) (i : X) :
    S.larger l i ^ h ≤ S.both l h i := by
  rw [larger,both,cold,hot,← mul_neg,exp_nat_mul]
  rcases le_total ((S.line i).square Ω l) (exp (-(S.line i).gap Ω l)) with hx|hx
  · rw [max_eq_right hx]
    exact le_add_of_nonneg_left (S.cold_nonneg _ _ _)
  rw [max_eq_left hx]
  exact le_add_of_nonneg_right (by positivity)

theorem joint_power (l : ℝ) (h : ℕ) (i j : X) :
    max (S.larger l i) (S.larger l j) ^ h ≤ S.both l h i + S.both l h j := by
  rcases le_total (S.larger l i) (S.larger l j) with hx|hx
  · rw [max_eq_right hx]
    exact (S.larger_power _ _ _).trans (le_add_of_nonneg_left (S.both_nonneg _ _ _))
  rw [max_eq_left hx]
  exact (S.larger_power _ _ _).trans (le_add_of_nonneg_right (S.both_nonneg _ _ _))

include D

theorem larger_le (i : X) : S.larger l i ≤ 1 :=
  max_le ((S.line i).square_le_one _ D.ang D.acute)
    (exp_le_one_iff.mpr (neg_nonpos.mpr ((S.line i).gap_nonneg _ D.ang D.acute)))

theorem difference (hn : 0 < n) (hd : 0 < d) (hm : m ≤ n)
    (ht : 0 ≤ t) (ht' : |t-m| ≤ 3)
    (hh : h ≤ retained d m) (i : X) :
    |S.cold l m i - S.hot l t i| ≤ cost d / (1+m) * S.both l h i := by
  have hp := cost_pos d
  refine (Arc.arc_bound D Ω (S.line i) hn hd hm ht ht'
    (le_max_left _ _) (le_max_right _ _)).trans ?_
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one (S.larger_pos l i).le
    (S.larger_le D i) hh).trans (S.larger_power _ _ _)) (by positivity)

theorem product_difference (hn : 0 < n) (hd : 0 < d) (hm : m ≤ n) (hk : k ≤ n)
    (ht : 0 ≤ t) (ht' : |t-m| ≤ 3) (hu : 0 ≤ u) (hu' : |u-k| ≤ 3)
    (hh : h ≤ retained d m + retained d k) (i j : X) :
    |S.cold l m i * S.cold l k j - S.hot l t i * S.hot l u j| ≤
      pairCost d m k * (S.both l h i + S.both l h j) := by
  let R := max (S.larger l i) (S.larger l j)
  have hi : S.larger l i ≤ R := le_max_left _ _
  have hj : S.larger l j ≤ R := le_max_right _ _
  refine (compare_product D Ω (S.line i) (S.line j) hn hd hm hk ht ht' hu hu'
    ((le_max_left _ _).trans hi) ((le_max_right _ _).trans hi)
    ((le_max_left _ _).trans hj) ((le_max_right _ _).trans hj)
    (max_le (S.larger_le D i) (S.larger_le D j)) hh).trans ?_
  exact mul_le_mul_of_nonneg_left (S.joint_power l h i j) (pairCost_pos _ _ _).le

theorem size_difference (hn : 0 < n) (hd : 0 < d) (hm : m ≤ n)
    (ht : 0 ≤ t) (ht' : |t-m| ≤ 3) (hh : h ≤ retained d m) :
    |S.squareSize l m - heatSize C l n t| ≤
      cost d / (1+m) * ∑ i, S.both l h i := by
  rw [squareSize,heatSize,S.heat_trace,← sum_sub_distrib,Finset.mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => S.difference D hn hd hm ht ht' hh i)

end Quench.Potts.RowSpectrum
