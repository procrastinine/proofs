import Kpz.YangianEnergy.OpenSaw

/-!
# A free restriction of the hierarchy

Iterating the boost which vanishes at the closing bond constructs an
operator with two locality properties. Its difference from the periodic
charge is supported at the two ends. The same holds for its commutator
with the ordered spin. No matrix coefficients of a specific Lie algebra
are used.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.ThermalHierarchy
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.Yangian

open Periodic Fin.NatCast

variable {N d m n L : ℕ} [NeZero d] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    {h : Two d} {q : One d} {σ : ℝ} {v : Fin N → ℝ}

namespace Periodic

variable {i : Fin L} {r : ℕ} {A B : ChainOp d L}

omit [NeZero d] in
lemma Around.prod (ha : Around i r A) (hb : Around i r B) : Around i r (A*B) :=
  fun k hk Z => (ha k hk Z).mul_right (hb k hk Z)

omit [NeZero d] in
lemma Around.bracket (ha : Around i r A) (hb : Around i r B) : Around i r (adM A B) := by
  rw [ad_apply]
  exact (ha.prod hb).sub (hb.prod ha)

omit [NeZero d] in
lemma Around.point (i : Fin L) (q : One d) (r : ℕ) : Around i r (loc i q) :=
  fun _ hk _ => loc_comm hk.ne _ _

omit [NeZero d] in
lemma Around.neg (ha : Around i r A) : Around i r (-A) :=
  fun k hk Z => (ha k hk Z).neg_right

omit [NeZero d] in
lemma Around.boundary (hL : 4 ≤ L) (h : Two d) :
    Around (0 : Fin L) 1 (link hL h (-1)) := by
  intro k hk Z
  apply (local_link hL h (-1)).away
  simp [segment_end,segment_zero,hk.ne,show k ≠ -1 by simpa only [zero_sub] using hk.symm.prev.ne.symm]

omit [NeZero d] in
lemma ad_derivation {ι : Type*} [Fintype ι] [DecidableEq ι] (X Y Z : Mat ι) :
    adM X (adM Y Z) = adM (adM X Y) Z + adM Y (adM X Z) := by
  simp only [ad_apply]
  noncomm_ring

end Periodic

namespace RationalSquare

variable (Q : RationalSquare V) (hL : 4 ≤ L)

def freeCharge : ℕ → ChainOp d L
  | 0 => hamiltonian hL Q.h8 - link hL Q.h8 (-1)
  | j+1 => -Complex.I • adM (saw hL Q.h8 (-1)) (freeCharge j)

omit [NeZero d] in
theorem free_spin (j : ℕ) (v : Fin N → ℝ) :
    Commute (Q.freeCharge hL j) (charge (V.act v)) := by
  have hc : Commute Q.h8 (total (V.act v)) := Q.invariant.act v
  induction j with
  | zero =>
    rw [freeCharge,hamiltonian]
    exact (Commute.sum_left _ _ _ (fun i _ => link_charge hL hc i)).sub_left
      (link_charge hL hc (-1))
  | succ j ih =>
    rw [freeCharge,ad_apply]
    have hb := saw_spin hL hc (-1)
    exact ((hb.mul_left ih).sub_left (ih.mul_left hb)).smul_left _

lemma width_single (j : ℕ) : width (axis j) ≤ j+2 := by
  apply width_le.mpr
  simp [axis]

theorem free_difference {j : ℕ} (hj : j+2 ≤ L) :
    Around (0 : Fin L) (2*j+2) (Q.chargeAt L j - Q.freeCharge hL j) := by
  induction j with
  | zero =>
    rw [freeCharge,Q.chargeAt_zero hL,sub_sub_cancel]
    exact (Around.boundary hL Q.h8).enlarge (by omega)
  | succ j ih =>
    have hw := width_single j
    have he := Q.saw_flow hL (c := axis j) (by omega) (-1)
    rw [shift_axis,Q.flow_axis,Q.flow_axis] at he
    rw [freeCharge,← sub_add_cancel (Q.chargeAt L (j+1)) ((L:ℂ) • Q.seamFlux (axis j)),
      ← he,add_sub_right_comm,← smul_sub,← map_sub]
    exact (((ih (by omega)).sum_ad (saw_local hL Q.h8 (-1))).smul _ |>.enlarge
      (by omega)).add (((Q.seamFlux_around hL (axis j)).smul _).enlarge (by omega))

theorem free_point {j : ℕ} (hj : j+2 ≤ L) (q : One d) :
    Around (0 : Fin L) (2*j+2) (adM (loc 0 q) (Q.freeCharge hL j)) := by
  have hq := Around.point (0 : Fin L) q 0
  have hx := hq.sum_ad (fun i => Q.local_densityAt i j)
  have he : Around (0 : Fin L) (2*j+2) (adM (loc 0 q) (Q.chargeAt L j)) := by
    rw [ad_skew]
    exact hx.neg.enlarge (by omega)
  have ht := he.sub ((hq.enlarge (show 0 ≤ 2*j+2 by omega)).bracket (Q.free_difference hL hj))
  rw [map_sub,sub_sub_cancel] at ht
  exact ht

theorem free_ordered {j : ℕ} (hj : j+2 ≤ L) (v : Fin N → ℝ) :
    Around (0 : Fin L) (2*j+2)
      (adM (ordered V (V.act v) L) (Q.freeCharge hL j)) := by
  induction j with
  | zero =>
    rw [freeCharge,(Q.test v).open_away Q.herm Q.invariant]
    have hb := (Around.point (-1 : Fin L) (V.act v) 1)
    rw [← zero_sub] at hb
    exact ((Around.point _ _ _).sub hb.next).smul _
  | succ j ih =>
    have hh := (ih (by omega)).sum_ad (saw_local hL Q.h8 (-1))
    have ht := Q.free_point hL (j := j) (by omega) (V.act v)
    rw [freeCharge,map_smul,ad_derivation,(Q.test v).open_saw Q.herm Q.invariant,
      ad_skew ((Complex.I * ((2:ℝ):ℂ)) • _),map_smul,map_sub,
      ad_eq_zero (Q.free_spin hL j v).eq,map_smul,zero_sub,
      ad_skew (Q.freeCharge hL j),smul_neg (L:ℂ),neg_neg]
    exact (((ht.smul _).smul _).neg.enlarge (by omega) |>.add (hh.enlarge (by omega))).smul _

end RationalSquare
end Kpz.Yangian
