import Kpz.YangianEnergy.Saw

/-!
# How the boost moves a partial spin charge

When the linear weight vanishes at one cut, its commutator with
the spin of an arc ending at that cut is supported only at the
other endpoint. This gives the endpoint term in the Jacobi identity
for a current.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy

namespace Periodic

variable {d L : ℕ} [NeZero L] {q : One d} {A : Fin L → ChainOp d L}

lemma arc_shift (j : Fin L) (q : One d) :
    arcSpin 0 j q = ∑ i ∈ range (j.val+1), loc (i:Fin L) q := by
  simpa using (arcSpin_eq 0 q j.isLt).symm

lemma arc_continuity (hc : ∀ i, Commute (A i) (charge q)) (j : Fin L) :
    Complex.I • adM (∑ i, A i) (arcSpin 0 j q) =
      cutCurrent A q (-1) - cutCurrent A q j := by
  rw [arc_shift, map_sum, Finset.smul_sum]
  simp_rw [cut_continuity hc]
  simpa using Finset.sum_range_sub' (fun k => cutCurrent A q ((k:Fin L)-1)) (j.val+1)

theorem weighted_cut (hL : 4 ≤ L) {h : Two d} (hc : Commute h (total q))
    (f : Fin L → ℂ) (j : Fin L) :
    cutCurrent (fun i => f i • link hL h i) q j = f j • outgoing hL h q j := by
  rw [cutCurrent, Finset.sum_eq_single j]
  · rw [contribution, arcSpin, arc_self, sum_singleton, outgoing,
      ad_apply, ad_apply, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_comm]
  · intro i _ hi
    have := Fin.val_ne_zero_iff.mpr (sub_ne_zero.mpr hi.symm)
    have hl : Local i 2 (f i • link hL h i) :=
      fun X hx => (local_link hL h i X hx).smul_right _
    exact contribution_vanish hl ((link_charge hL hc i).smul_left _) (by omega)
  · simp

theorem saw_arc (hL : 4 ≤ L) {h : Two d} (hc : Commute h (total q)) (j : Fin L) :
    Complex.I • adM (saw hL h j) (arcSpin 0 j q) =
      ramp j (-1) • outgoing hL h q (-1) := by
  rw [saw, arc_continuity (fun i => (link_charge hL hc i).smul_left _),
    weighted_cut hL hc, weighted_cut hL hc, show ramp j j = 0 by simp [ramp],
    zero_smul, sub_zero]

theorem saw_site (hL : 4 ≤ L) {h : Two d} (hc : Commute h (total q)) (j : Fin L)
    (hj : j ≠ 0) :
    Complex.I • adM (saw hL h j) (loc j q) = -outgoing hL h q (j-1) := by
  have hd : ramp j (j-1) = -1 := by
    have he := ramp_diff j j
    rw [show ramp j j = 0 by simp [ramp], ite_eq_right hj, sub_zero, zero_sub] at he
    simpa using congrArg Neg.neg he
  rw [saw, cut_continuity (fun i => (link_charge hL hc i).smul_left _),
    weighted_cut hL hc, weighted_cut hL hc, hd, show ramp j j = 0 by simp [ramp],
    zero_smul, sub_zero, neg_one_smul]

end Periodic
end Kpz.Yangian
