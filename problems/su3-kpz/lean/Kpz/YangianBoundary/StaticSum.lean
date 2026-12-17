import Kpz.YangianBoundary.StaticPairs
import Kpz.ThermalState.CutLimit

/-!
# Absolute convergence across a cut

For the symmetrized two-point function the thermodynamic susceptibility
and the boundary correction are both ordinary sums. Each separation
contributes to the latter once for every pair crossing the cut.
-/

noncomputable section
open Finset Filter Topology
open Kpz.ThermalState

namespace Kpz.ThermalTransport.Correlation

variable (Y : Correlation)

/-- The estimate on positions to the right of the origin suffices
for all crossing sums. -/
def DecaysRight : Prop :=
  ∃ A r : ℝ, 0 < A ∧ 0 < r ∧ r < 1 ∧ ∀ i : ℕ, |Y.C 0 i| ≤ A * r^i

theorem DecaysRight.quadrant_summable {Y : Correlation} (h : Y.DecaysRight) :
    Summable (fun p : ℕ × ℕ => Y.C 0 (p.1+p.2+1:ℕ)) := by
  obtain ⟨A,r,hA,hr,hr',he⟩ := h
  have hs := (summable_geometric_of_lt_one hr.le hr').norm
  refine ((summable_mul_of_summable_norm hs hs).mul_left A).of_norm_bounded fun p => ?_
  rw [Real.norm_eq_abs,← pow_add]
  exact (he _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hr.le hr'.le (Nat.le_succ _)) hA.le)

theorem DecaysRight.moment_summable {Y : Correlation} (h : Y.DecaysRight) :
    Summable (fun r : ℕ => ((r+1:ℕ):ℝ) * Y.C 0 (r+1:ℕ)) := by
  obtain ⟨A,r,hA,hr,hr',he⟩ := h
  have hs := summable_pow_mul_geometric_of_norm_lt_one 1 (r:=r)
    (by rwa [Real.norm_of_nonneg hr.le])
  refine (((summable_nat_add_iff 1).mpr hs).mul_left A).of_norm_bounded fun p => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),pow_one,mul_left_comm A]
  exact mul_le_mul_of_nonneg_left (he _) (by positivity)

open Finset.HasAntidiagonal in
theorem DecaysRight.tsum_quadrant {Y : Correlation} (h : Y.DecaysRight) :
    (∑' p : ℕ × ℕ, Y.C 0 (p.1+p.2+1:ℕ)) = crossingMoment Y.C 0 := by
  let f := fun p : ℕ × ℕ => Y.C 0 (p.1+p.2+1:ℕ)
  have hs : Summable (fun p : (Σ n : ℕ, antidiagonal n) => f (sigmaAntidiagonalEquivProd p)) :=
    sigmaAntidiagonalEquivProd.summable_iff.mpr h.quadrant_summable
  rw [← sigmaAntidiagonalEquivProd.tsum_eq f,
    Summable.tsum_sigma' (fun _ => (hasSum_fintype _).summable) hs,crossingMoment]
  refine tsum_congr fun n => ?_
  calc
    _ = ∑ _ ∈ antidiagonal n, Y.C 0 (n+1:ℕ) := by
      rw [tsum_fintype]
      conv_rhs => rw [← sum_finset_coe]
      refine sum_congr rfl fun p _ => ?_
      change Y.C 0 (p.val.1+p.val.2+1:ℕ) = _
      rw [mem_antidiagonal.mp p.property]
    _ = _ := by rw [sum_const,Nat.card_antidiagonal,nsmul_eq_mul]

/-- Two independent cutoffs suffice. -/
theorem DecaysRight.rectangle {Y : Correlation} (h : Y.DecaysRight)
    {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    Tendsto (fun n => ∑ p ∈ range (a n) ×ˢ range (b n), Y.C 0 (p.1+p.2+1:ℕ))
      atTop (𝓝 (crossingMoment Y.C 0)) := by
  rw [← h.tsum_quadrant]
  refine h.quadrant_summable.hasSum.comp ?_
  refine tendsto_atTop.mpr fun s => ?_
  filter_upwards [ha.eventually (eventually_gt_atTop (s.sup Prod.fst)),
    hb.eventually (eventually_gt_atTop (s.sup Prod.snd))] with n hn hn' p hp
  exact mem_product.mpr ⟨mem_range.mpr ((le_sup (f:=Prod.fst) hp).trans_lt hn),
    mem_range.mpr ((le_sup (f:=Prod.snd) hp).trans_lt hn')⟩

end Kpz.ThermalTransport.Correlation
