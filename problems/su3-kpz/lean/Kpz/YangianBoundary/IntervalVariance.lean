import Kpz.YangianBoundary.StaticSum

/-!
# Boundary correction to the variance of an interval

The exact remainder after the two boundary corrections is twice
the covariance of two half-lines separated by the entire interval.
Exponential decay controls this remainder with the original rate.
-/

noncomputable section
open Finset Filter Topology Kpz.ThermalState

namespace Kpz.ThermalTransport.Correlation

variable (Y : Correlation)

def intervalVariance (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n, Y.C 0 ((j:ℤ) - i)

def gapMoment (n : ℕ) : ℝ :=
  ∑' p : ℕ × ℕ, Y.C 0 (p.1 + n + p.2 + 1 : ℕ)

variable {Y}
variable (hs : Y.DecaysRight) (he : ∀ x : ℤ, Y.C 0 (-x) = Y.C 0 x)

include he in
theorem chi_one_side : Y.χ = Y.C 0 0 + 2 * ∑' i : ℕ, Y.C 0 (i+1:ℕ) := by
  have h : Summable (fun i : ℕ => Y.C 0 i) :=
    (Y.summable_abs 0).of_abs.comp_injective Nat.cast_injective
  rw [χ,← tsum_nat_add_neg_add_one (Y.summable_abs 0).of_abs]
  simp only [he,← Int.natCast_succ]
  rw [h.tsum_add ((summable_nat_add_iff 1).mpr h),h.tsum_eq_zero_add,Nat.cast_zero]
  ring

include he in
theorem variance_succ (n : ℕ) :
    Y.intervalVariance (n+1) = Y.intervalVariance n + Y.C 0 0 +
      2 * ∑ i ∈ range n, Y.C 0 (i+1:ℕ) := by
  have h₁ : ∑ i ∈ range n, Y.C 0 ((n:ℤ)-i) = ∑ i ∈ range n, Y.C 0 (i+1:ℕ) := by
    rw [← sum_range_reflect (fun i => Y.C 0 (i+1:ℕ)) n]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    congr 1
    omega
  have h₂ (i : ℕ) : Y.C 0 ((i:ℤ)-n) = Y.C 0 ((n:ℤ)-i) := by
    rw [← he ((i:ℤ)-n),neg_sub]
  unfold intervalVariance
  rw [sum_range_succ]
  simp only [sum_range_succ _ n,sum_add_distrib,sub_self,h₂,h₁]
  ring

include hs

theorem gap_summable (n : ℕ) :
    Summable (fun p : ℕ × ℕ => Y.C 0 (p.1+n+p.2+1:ℕ)) := by
  exact hs.quadrant_summable.comp_injective (i:=fun p : ℕ × ℕ => (p.1+n,p.2))
    (by intro p q h; simp only [Prod.mk.injEq,add_left_inj] at h; exact Prod.ext h.1 h.2)

theorem gap_succ (n : ℕ) : Y.gapMoment n =
    (∑' i : ℕ, Y.C 0 (i+n+1:ℕ)) + Y.gapMoment (n+1) := by
  rw [gapMoment,gapMoment,(gap_summable hs n).tsum_prod,
    (gap_summable hs n).prod.tsum_eq_zero_add,(gap_summable hs (n+1)).tsum_prod]
  simp only [zero_add,show ∀ i : ℕ, i + 1 + n = i + (n + 1) by intro i; omega]
  congr 1
  exact tsum_congr fun i => by rw [Nat.add_comm n i]

include he in
theorem variance_exact (n : ℕ) :
    Y.intervalVariance n = n * Y.χ - 2 * crossingMoment Y.C 0 + 2 * Y.gapMoment n := by
  induction n with
  | zero =>
    rw [← hs.tsum_quadrant]
    simp [intervalVariance,gapMoment]
  | succ n ih =>
    have h : Summable (fun i : ℕ => Y.C 0 (i+1:ℕ)) :=
      (summable_nat_add_iff 1).mpr
        ((Y.summable_abs 0).of_abs.comp_injective (i:=fun i : ℕ => (i:ℤ)) Nat.cast_injective)
    rw [variance_succ he,ih,gap_succ hs n,chi_one_side he,← h.sum_add_tsum_nat_add n,
      Nat.cast_succ]
    ring

theorem gap_geometric :
    ∃ A r : ℝ, 0 < A ∧ 0 < r ∧ r < 1 ∧ ∀ n, |Y.gapMoment n| ≤ A * r^n := by
  obtain ⟨A,r,hA,hr,hr',h⟩ := hs
  have h₀ := (summable_geometric_of_lt_one hr.le hr').norm
  have h₁ := summable_mul_of_summable_norm h₀ h₀
  let T := ∑' p : ℕ × ℕ, r^p.1 * r^p.2
  have hT : 0 ≤ T := tsum_nonneg (fun _ => by positivity)
  refine ⟨1+A*T,r,by positivity,hr,hr',fun n => ?_⟩
  have hu := (gap_summable (Y:=Y) ⟨A,r,hA,hr,hr',h⟩ n).norm
  rw [← Real.norm_eq_abs,gapMoment]
  refine (norm_tsum_le_tsum_norm hu).trans ((hu.tsum_le_tsum ?_ (h₁.mul_left (A*r^n))).trans ?_)
  · intro p
    rw [Real.norm_eq_abs]
    refine (h _).trans ?_
    have := pow_le_pow_of_le_one hr.le hr'.le (Nat.le_succ (p.1+n+p.2))
    refine (mul_le_mul_of_nonneg_left this hA.le).trans_eq ?_
    rw [pow_add,pow_add]
    ring
  rw [tsum_mul_left,add_mul]
  exact le_add_of_nonneg_of_le (by positivity) (le_of_eq (by unfold T; ring))

end Kpz.ThermalTransport.Correlation
