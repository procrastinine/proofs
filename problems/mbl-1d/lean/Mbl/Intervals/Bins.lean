module

public import Mbl.Intervals.Grouping

/-!
# A finite cover for an excessive sum of logarithmic losses

A failed list test is a product inequality with each denominator
truncated above at one. This formulation also covers zero denominators.
Rounding the logarithmic losses down to integers costs at most one unit
per row, and the bins stop at the ceiling of the test threshold.
-/

@[expose] public section

noncomputable section

namespace Mbl.Intervals

open MeasureTheory Finset Mbl.Probability.Front
open scoped Topology

namespace Lists

variable {I : Type*} [Fintype I]

/-- Loss at least k for every row with a positive bin index.
At bin zero there is no restriction on the denominator. -/
def box (x : I → ℝ) (k : I → ℕ) := ∀ i, k i ≠ 0 → |x i| ≤ Real.exp (-(k i : ℝ))

/-- A failed list has an unusually small product of capped moduli.
This is equivalent to exceeding the sum-of-logarithms threshold for
nonzero entries and automatically includes every exact zero. -/
def excess (x : I → ℝ) (H : ℝ) := (∏ i, min 1 |x i|) < Real.exp (-H)

private lemma bin (x : ℝ) (m : ℕ) :
    ∃ k : ℕ, k ≤ m ∧ (k ≠ 0 → |x| ≤ Real.exp (-(k : ℝ))) ∧
      (k < m → Real.exp (-((k : ℝ) + 1)) ≤ min 1 |x|) := by
  let t := (Finset.range (m+1)).filter fun k : ℕ => k = 0 ∨ |x| ≤ Real.exp (-(k : ℝ))
  have ht : t.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inl rfl⟩⟩
  let k := t.max' ht
  have hk := mem_filter.mp (t.max'_mem ht)
  refine ⟨k,Nat.le_of_lt_succ (mem_range.mp hk.1),fun h => hk.2.resolve_left h,?_⟩
  intro h
  refine le_min (Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])) ?_
  by_contra! hh
  have hh' : k+1 ∈ t := mem_filter.mpr ⟨mem_range.mpr (by omega),
    Or.inr (by rw [Nat.cast_succ]; exact hh.le)⟩
  exact Nat.not_succ_le_self _ (t.le_max' _ hh')

/-- A cover by a bounded grid. The number of bins per row can grow
with H but the sum of their probability bounds will be geometric. -/
theorem cover [DecidableEq I] {x : I → ℝ} {H : ℝ} (h : excess x H) :
    ∃ k ∈ Fintype.piFinset (fun _ : I => Finset.range (⌈H⌉₊+1)),
      box x k ∧ H ≤ Fintype.card I + ∑ i, (k i : ℝ) := by
  let m := ⌈H⌉₊
  choose k hk hb ht using fun i => bin (x i) m
  refine ⟨k,Fintype.mem_piFinset.mpr (fun i => mem_range.mpr
    (Nat.lt_succ_of_le (hk i))),hb,?_⟩
  by_contra! hsum
  have hl (i : I) : k i < m := by
    have hd : (k i : ℝ) ≤ ∑ j, (k j : ℝ) :=
      single_le_sum (fun j _ => Nat.cast_nonneg (k j)) (mem_univ i)
    have hh : (k i : ℝ) < (m : ℝ) := by
      have hm : H ≤ (m : ℝ) := Nat.le_ceil _
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
    exact_mod_cast hh
  have hm : ∏ i, Real.exp (-((k i : ℝ)+1)) ≤ ∏ i, min 1 |x i| :=
    prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) (fun i _ => ht i (hl i))
  rw [← Real.exp_sum, sum_neg_distrib, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul,mul_one] at hm
  exact h.not_ge ((Real.exp_le_exp.mpr (by linarith :
    -H ≤ -((∑ i, (k i : ℝ)) + (Fintype.card I : ℝ)))).trans hm)

lemma box_sum [DecidableEq I] (m : ℕ) {s : ℝ} (hs : 0 < s) :
    ∑ k ∈ Fintype.piFinset (fun _ : I => Finset.range m),
      Real.exp (-s * ∑ i, (k i : ℝ)) ≤
      (1 - Real.exp (-s))⁻¹ ^ Fintype.card I := by
  have hq := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
  have hg := summable_geometric_of_lt_one (Real.exp_pos _).le hq
  have hw : ∑ j ∈ Finset.range m, Real.exp (-s * j) ≤ (1 - Real.exp (-s))⁻¹ := by
    simp_rw [mul_comm (-s), Real.exp_nat_mul]
    exact (hg.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
      (tsum_geometric_of_lt_one (Real.exp_pos _).le hq)
  simp_rw [mul_sum,Real.exp_sum]
  rw [← Finset.prod_univ_sum (fun _ : I => Finset.range m)
    (fun _ j => Real.exp (-s * (j : ℝ))),prod_const,card_univ]
  exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => (Real.exp_pos _).le)) hw _

/-- Exact interpretation as a sum of truncated logarithms, including
the convention that any zero denominator fails the test. -/
theorem excess_iff (x : I → ℝ) (H : ℝ) :
    excess x H ↔ (∃ i, x i = 0) ∨ H < ∑ i, max 0 (-Real.log |x i|) := by
  by_cases hz : ∃ i, x i = 0
  · refine iff_of_true ?_ (Or.inl hz)
    obtain ⟨i,hi⟩ := hz
    unfold excess
    rw [prod_eq_zero (mem_univ i) (by simp [hi])]
    exact Real.exp_pos _
  have he (i : I) : min 1 |x i| = Real.exp (-(max 0 (-Real.log |x i|))) := by
    have hp := abs_pos.mpr (show x i ≠ 0 from fun h => hz ⟨i,h⟩)
    rcases le_total 1 |x i| with h | h
    · rw [min_eq_left h,max_eq_left (neg_nonpos.mpr (Real.log_nonneg h)),neg_zero,Real.exp_zero]
    · rw [min_eq_right h,max_eq_right (neg_nonneg.mpr (Real.log_nonpos hp.le h)),neg_neg,
        Real.exp_log hp]
  simp_rw [excess,he,← Real.exp_sum,sum_neg_distrib,Real.exp_lt_exp,neg_lt_neg_iff,
    or_iff_right hz]

end Lists

end Mbl.Intervals
