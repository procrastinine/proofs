import Kpz.YangianBoundary.MicroscopicMoment
import Kpz.YangianBoundary.IntervalVariance

/-!
# The variance in a long interval of physical spins

Both the finite-interval variance and the product across a cut
are limits of finite-volume Gibbs expectations. The endpoint
correction in the former is the same first moment measured by
the latter.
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

def ringInterval (c : Flows) (n L : ℕ) : ℝ :=
  if h : L ≠ 0 then
    let _ : NeZero L := ⟨h⟩
    (gibbs (Q.flow L c) 1 (segmentSpin (V.act v) 0 n ^ 2)).re
  else 0

def ringCut (c : Flows) (a b L : ℕ) : ℝ :=
  if h : L ≠ 0 then
    let _ : NeZero L := ⟨h⟩
    (gibbs (Q.flow L c) 1 (crossing (V.act v) 0 a (a+b))).re
  else 0

theorem interval_pairs {L : ℕ} [NeZero L] (h : width c ≤ L) (hn : n ≤ L) :
    Q.ringInterval v c n L = ∑ i ∈ range n, ∑ j ∈ range n,
      (Q.siteRing c (V.act v) (V.act v) 1 0 ((j:ℤ)-i) L).re := by
  have he : gibbs (Q.flow L c) 1 (segmentSpin (V.act v) 0 n ^ 2) =
      connected (Q.flow L c) 1 (segmentSpin (V.act v) 0 n) (segmentSpin (V.act v) 0 n) := by
    rw [sq,connected,Q.segment_mean v h,zero_mul,sub_zero]
  rw [ringInterval,dite_eq_left (NeZero.ne L)]
  change (gibbs (Q.flow L c) 1 (segmentSpin (V.act v) 0 n ^ 2)).re = _
  rw [he,segmentSpin,connected_sum_left]
  simp only [connected_sum_right,Complex.re_sum]
  rw [← Finset.sum_product',← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => (p.1.val,p.2.val)) ?_ ?_ ?_ ?_
  · intro p hp
    simpa only [mem_product,mem_filter,mem_univ,true_and,Nat.zero_le,mem_range] using hp
  · intro p hp q hq e
    exact Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))
  · intro p hp
    simp only [mem_product,mem_range] at hp
    refine ⟨(⟨p.1,by omega⟩,⟨p.2,by omega⟩),?_,rfl⟩
    simpa only [mem_product,mem_filter,mem_univ,true_and,Nat.zero_le] using hp
  intro p hp
  rw [Q.siteRing_at 1 h]

variable (hv : V.act v ≠ 0)

theorem interval_limit (n : ℕ) :
    Tendsto (fun L => Q.ringInterval v c n (m*L)) atTop
      (𝓝 ((Q.physicalCharge hc v 1 hv).correlation.intervalVariance n)) := by
  have ht := tendsto_finsetSum (range n) fun i _ =>
    tendsto_finsetSum (range n) fun j _ => Q.spin_limit hc v 1 hv 0 ((j:ℤ)-i)
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop n] with L hL hn
  let _ : NeZero L := ⟨by omega⟩
  exact (Q.interval_pairs v ((Nat.le_of_succ_le hc).trans (Nat.le_mul_of_pos_right _ hL))
    (hn.trans (Nat.le_mul_of_pos_left _ (NeZero.pos m)))).symm

theorem cut_limit (a b : ℕ) :
    Tendsto (fun L => Q.ringCut v c a b (m*L)) atTop
      (𝓝 (∑ p ∈ range a ×ˢ range b, (Q.physicalCharge hc v 1 hv).correlation.C 0
        (p.1+p.2+1:ℕ))) := by
  have ht := tendsto_finsetSum (range a ×ˢ range b)
    fun p _ => Q.spin_limit hc v 1 hv 0 (p.1+p.2+1:ℕ)
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (a+b)] with L hL hn
  let _ : NeZero L := ⟨by omega⟩
  have h := Q.crossing_pairs v ((Nat.le_of_succ_le hc).trans (Nat.le_mul_of_pos_right _ hL))
    a b a le_rfl (hn.trans (Nat.le_mul_of_pos_left _ (NeZero.pos m)))
  rw [Nat.sub_self] at h
  rw [ringCut,dite_eq_left (NeZero.ne _)]
  exact h.symm

include hc hv

theorem moment_cut :
    Tendsto (fun n => limUnder atTop fun L => Q.ringCut v c (n+1) n (m*L))
      atTop (𝓝 (Q.moment v c)) := by
  refine (Q.static_series hc v hv).2.2.congr ?_
  exact fun n => (Q.cut_limit hc v hv (n+1) n).limUnder_eq.symm

theorem variance_correction :
    ∃ A r : ℝ, 0 < A ∧ 0 < r ∧ r < 1 ∧ ∀ n,
      |(limUnder atTop fun L => Q.ringInterval v c n (m*L)) -
        (n * Q.susceptibility v c - 2 * Q.moment v c)| ≤ A * r^n := by
  have hd := Q.static_decay hc v hv
  have he := Q.static_even hc v 1 hv
  obtain ⟨A,r,hA,hr,hr',h⟩ := Correlation.gap_geometric hd
  have hs := Q.physical_susceptibility hc v 1 hv
  rw [one_smul] at hs
  refine ⟨2*A,r,by positivity,hr,hr',fun n => ?_⟩
  rw [(Q.interval_limit hc v hv n).limUnder_eq,Correlation.variance_exact hd he,hs,
    ← Q.microscopic_moment hc v hv,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (h n) (by norm_num)

end Kpz.Yangian.RationalSquare
