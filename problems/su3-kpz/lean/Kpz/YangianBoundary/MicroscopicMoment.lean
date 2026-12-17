import Kpz.YangianBoundary.StaticSum

/-!
# The first spatial moment of the microscopic two-point function

The crossing on the growing periodic ring has the same limit as a
sum of equal-time correlations in infinite volume. This identifies
the derivative potential directly with an absolutely convergent
series in physical distances.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.RationalSquare

open Kpz.Setting Cells Periodic

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

open Kpz.Singlet Kpz.Experiment Kpz.ThermalTransport
open scoped Fin.CommRing

variable (hv : V.act v ≠ 0)

lemma static_even (x : ℤ) :
    (Q.physicalCharge hc v β hv).correlation.C 0 (-x) =
      (Q.physicalCharge hc v β hv).correlation.C 0 x := by
  refine tendsto_nhds_unique ((Q.spin_limit hc v β hv 0 (-x)).congr' ?_)
    (Q.spin_limit hc v β hv 0 x)
  filter_upwards [eventually_ge_atTop 1] with L hL
  let _ : NeZero L := ⟨by omega⟩
  rw [Q.siteRing_even β ((Nat.le_of_succ_le hc).trans
    (Nat.le_mul_of_pos_right m hL))]

private lemma growing : Tendsto (fun n : ℕ => n*32) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop b] with n hn
  omega

theorem static_decay :
    (Q.physicalCharge hc v 1 hv).correlation.DecaysRight := by
  obtain ⟨A,r,hA,hr,hr',he⟩ := Q.spin_ring_decay (Nat.le_of_succ_le hc) (V.act v)
  refine ⟨A,r,hA,hr,hr',fun i => ?_⟩
  refine le_of_tendsto ((Q.spin_limit hc v 1 hv 0 i).comp growing).abs ?_
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop i] with n hn hi
  exact (Complex.abs_re_le_norm _).trans (he n hn i (le_trans (show i ≤ n*8 by omega)
    (Nat.le_mul_of_pos_left _ (NeZero.pos m))))

theorem microscopic_moment :
    Q.moment v c = crossingMoment (Q.physicalCharge hc v 1 hv).correlation.C 0 := by
  let Y := (Q.physicalCharge hc v 1 hv).correlation
  let s := fun n => range (m*n*4) ×ˢ range (m*n*4)
  let f := fun (n : ℕ) (p : ℕ × ℕ) =>
    if p ∈ s n then
      (Q.siteRing c (V.act v) (V.act v) 1 0 (p.1+p.2+1:ℕ) (m*(n*32))).re else 0
  have ht : Tendsto (fun n => ∑' p, f n p) atTop (𝓝 (Q.moment v c)) := by
    refine (Q.moment_limit v (Nat.le_of_succ_le hc)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    let _ : NeZero n := ⟨by omega⟩
    rw [Q.ringMoment_pairs v (Nat.le_of_succ_le hc),tsum_eq_sum
      (s:=s n) (fun p hp => show f n p = 0 by exact ite_eq_right hp)]
    exact sum_congr rfl fun p hp => (ite_eq_left hp).symm
  obtain ⟨A,r,hA,hr,hr',he⟩ := Q.spin_ring_decay (Nat.le_of_succ_le hc) (V.act v)
  have hs := (summable_geometric_of_lt_one hr.le hr').norm
  rw [← (Q.static_decay hc v hv).tsum_quadrant]
  refine tendsto_nhds_unique ht (tendsto_tsum_of_dominated_convergence
    ((summable_mul_of_summable_norm hs hs).mul_left A) (fun p => ?_) ?_)
  · refine ((Q.spin_limit hc v 1 hv 0 (p.1+p.2+1:ℕ)).comp growing).congr' ?_
    filter_upwards [eventually_gt_atTop (max p.1 p.2)] with n hn
    have := Nat.le_mul_of_pos_left n (NeZero.pos m)
    refine (ite_eq_left (show p ∈ s n from ?_)).symm
    simp only [s,mem_product,mem_range]
    omega
  filter_upwards [eventually_ge_atTop 1] with n hn p
  simp only [f]
  split_ifs with hp
  · simp only [s,mem_product,mem_range] at hp
    rw [Real.norm_eq_abs,← pow_add]
    refine (Complex.abs_re_le_norm _).trans ((he n hn _ ?_).trans ?_)
    · rw [← Nat.mul_assoc]
      omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr'.le (Nat.le_succ _)) hA.le
  rw [norm_zero]
  positivity

theorem static_series :
    HasSum (fun x : ℤ => (Q.physicalCharge hc v 1 hv).correlation.C 0 x)
      (Q.susceptibility v c) ∧
    HasSum (fun r : ℕ => ((r+1:ℕ):ℝ) * (Q.physicalCharge hc v 1 hv).correlation.C 0 (r+1:ℕ))
      (Q.moment v c) ∧
    Tendsto (fun n : ℕ => ∑ p ∈ range (n+1) ×ˢ range n,
      (Q.physicalCharge hc v 1 hv).correlation.C 0 (p.1+p.2+1:ℕ))
      atTop (𝓝 (Q.moment v c)) := by
  have hd := Q.static_decay hc v hv
  rw [Q.microscopic_moment hc v hv]
  refine ⟨?_,hd.moment_summable.hasSum,hd.rectangle (tendsto_add_atTop_nat 1) tendsto_id⟩
  have hs := Q.physical_susceptibility hc v 1 hv
  rw [one_smul] at hs
  rw [← hs]
  exact ((Q.physicalCharge hc v 1 hv).correlation.summable_abs 0).of_abs.hasSum

end Kpz.Yangian.RationalSquare
