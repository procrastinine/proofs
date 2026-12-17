import Kpz.YangianBoundary.SpinDecay
import Kpz.YangianEnergy.Moment

/-!
# Counting the physical pairs across a cut

A rectangular sum of pairs uses the distance from each end of the cut
as its two coordinates. The identity is exact at each ring size and
does not require reflection symmetry of the Hamiltonian.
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

variable {L : ℕ} [NeZero L]

lemma siteRing_pair (h : width c ≤ L) (q : One d) (x : ℤ) (i j : Fin L)
    (he : (x : Fin L) + i = j) :
    Q.siteRing c q q β 0 x L = connected (Q.flow L c) β (loc i q) (loc j q) := by
  rw [siteRing,dite_eq_left (NeZero.ne L),sitePair_add (Q.translation_flow h) q q β 0 _ _ i,
    zero_add,he,sitePair,evo_zero_time]

lemma siteRing_even (h : width c ≤ L) (q : One d) (x : ℤ) :
    Q.siteRing c q q β 0 (-x) L = Q.siteRing c q q β 0 x L := by
  rw [Q.siteRing_pair β h q (-x) (x:Fin L) 0 (by simp),Q.siteRing_pair β h q x 0 (x:Fin L)
      (by simp),connected,connected,pair_comm,mul_comm (gibbs _ _ (loc (x:Fin L) q))]

lemma siteRing_at (h : width c ≤ L) (q : One d) (i j : Fin L) :
    Q.siteRing c q q β 0 ((j.val:ℤ)-i.val) L =
      connected (Q.flow L c) β (loc i q) (loc j q) := by
  apply Q.siteRing_pair β h
  simp

lemma crossing_pairs (h : width c ≤ L) (a b k : ℕ) (ha : a ≤ k) (hb : k+b ≤ L) :
    (gibbs (Q.flow L c) 1 (crossing (V.act v) (k-a) k (k+b))).re =
      ∑ p ∈ range a ×ˢ range b,
        (Q.siteRing c (V.act v) (V.act v) 1 0 ((p.1+p.2+1:ℕ):ℤ) L).re := by
  have he : gibbs (Q.flow L c) 1 (crossing (V.act v) (k-a) k (k+b)) =
      connected (Q.flow L c) 1 (segmentSpin (V.act v) (k-a) k)
        (segmentSpin (V.act v) k (k+b)) := by
    rw [crossing,connected,Q.segment_mean v h,zero_mul,sub_zero]
  rw [he,segmentSpin,segmentSpin,connected_sum_left]
  simp only [connected_sum_right,Complex.re_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun p _ => (k-1-p.1.val,p.2.val-k)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_product,mem_filter,mem_univ,true_and] at hp
    simp only [mem_product,mem_range]
    omega
  · intro p hp p' hp' hh
    simp only [mem_product,mem_filter,mem_univ,true_and] at hp hp'
    rw [Prod.mk.injEq] at hh
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro p hp
    simp only [mem_product,mem_range] at hp
    refine ⟨(⟨k-1-p.1,by omega⟩,⟨k+p.2,by omega⟩),?_,?_⟩
    · simp only [mem_product,mem_filter,mem_univ,true_and]
      omega
    · apply Prod.ext <;> dsimp <;> omega
  intro p hp
  simp only [mem_product,mem_filter,mem_univ,true_and] at hp
  rw [← Q.siteRing_at 1 h]
  congr 2
  omega

theorem ringMoment_pairs [NeZero n] (h : width c ≤ m) :
    Q.ringMoment v c (m*n) =
      ∑ p ∈ range (m*n*4) ×ˢ range (m*n*4),
        (Q.siteRing c (V.act v) (V.act v) 1 0 ((p.1+p.2+1:ℕ):ℤ) (m*(n*32))).re := by
  have hL := h.trans (Nat.le_mul_of_pos_right m (NeZero.pos (n*32)))
  rw [Q.ringMoment_explicit v c (Nat.mul_assoc ..),
    ← Q.crossing_pairs v hL _ _ (m*n*16) (by omega) (by rw [← Nat.mul_assoc]; omega),
    show m*n*16 - m*n*4 = m*n*12 by omega,show m*n*16 + m*n*4 = m*n*20 by omega]

end Kpz.Yangian.RationalSquare
