import Kpz.ThermalState.MarkBridge
import Kpz.ThermalState.Ward

/-!
# Exact marked-current cancellations

For a nearest-neighbour chain the complete interval or pair of
intervals covering a bond suffices for both current tests. The total
spin gives zero by conservation. The ordered Yangian charge gives
the endpoint coefficient times the temperature-averaged static
susceptibility. Both formulas use the ordinary complex product.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
open Kpz.Rows Kpz.Experiment
variable {N d n m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

theorem current_at_center {q : One d} (hc : η.Conserves q) (n : ℕ) :
    padL d 0 (edges n+1) (n+1) 2 (η.jcur2 q) = chainJ η q n := by
  have hb : n+1+2 ≤ edges n+1 := by unfold edges; omega
  have hd : spinDeriv η.h (loc 0 q + loc 1 q) = 0 := by
    rw [spinDeriv, show η.h * (loc 0 q + loc 1 q) = _ from hc, sub_self, smul_zero]
  have he : η.jcur2 q = -spinDeriv η.h (loc 0 q) := by
    rw [spinDeriv, Matrix.mul_add, Matrix.add_mul, add_sub_add_comm, smul_add] at hd
    exact eq_neg_of_add_eq_zero_right hd
  have hj : chainBond η (middle n) = padL d 0 (edges n+1) (n+1) 2 η.h := by
    unfold chainBond middle Bond.bondF
    rw [dite_eq_left (by omega), sub_zero, Int.toNat_natCast]
  rw [he, chainJ, hj, spinDeriv, map_neg, map_smul, map_sub, padL_mul hb, padL_mul hb,
    padL_loc hb 0 0 (middle n).castSucc (by simp [middle])]

variable (he : η.h = toCfg h) (hi : Invariant V h)
include he hi

theorem current_spin_zero (v w : Fin N → ℝ) (β : ℝ) (n : ℕ) :
    gibbs (chainH η n) β (chainJ η (V.act v) n * sumSpin (V.act w) (edges n+1)) = 0 := by
  have hc : Commute (chainH η n) (sumSpin (V.act w) (edges n+1)) :=
    η.HZ_comm_total (invariant_conserves he hi w) _ _
  have hz : spinDeriv (chainH η n) (sumSpin (V.act w) (edges n+1)) = 0 := by
    rw [spinDeriv, hc.eq, sub_self, smul_zero]
  have h := gibbs_spinDeriv (chainH η n) (chainH η n)
    (chainQ (V.act v) n * sumSpin (V.act w) (edges n+1)) β (Commute.refl _)
  rw [spinDeriv_mul, hz, Matrix.mul_zero, add_zero] at h
  rw [← chain_current he hi v n, current, Matrix.neg_mul, gibbs_neg, h, neg_zero]

/-- The one-charge term vanishes for arbitrary spin directions in
the current and in the total charge. -/
theorem marked_current_spin (v w : Fin N → ℝ) (β : ℝ) (S : Scale (Z η β)) :
    HasSum (fun m => ((law η β S).mark m:ℂ) *
      markedPair η β (η.jcur2 (V.act v)) (sumSpin (V.act w)) m) 0 := by
  apply (trims_spin V _ w).hasSum he hi β S (spin_norm _)
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  simp only [current_at_center (invariant_conserves he hi v), current_spin_zero he hi]

/-- The ordered-charge term has the same signed overlap as on the
full infinite line. -/
theorem marked_current_yangian {y : Fin N → ℝ} (hy : y ≠ 0) (ht : Test V h σ (V.act y))
    (v : Fin N → ℝ) (β : ℝ) (S : Scale (Z η β)) :
    HasSum (fun m => ((law η β S).mark m:ℂ) *
      markedPair η β (η.jcur2 (V.act v)) (ordered V (V.act v)) m)
      ((σ:ℂ) * meanSusceptibility (susceptibility η (V.act v)) β) := by
  apply (trims_current he hi v (V.act v)).hasSum he hi β S (ordered_norm _ _)
  simp_rw [current_at_center (invariant_conserves he hi v)]
  exact free_overlap he hi hy ht v β

end Kpz.ThermalState.Block
