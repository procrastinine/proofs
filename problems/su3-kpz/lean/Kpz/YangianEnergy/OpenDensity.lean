import Kpz.YangianEnergy.OpenProbe
import Kpz.YangianBoundary.OpenPrefix

/-!
# Equality of the bulk densities on open and periodic chains

The last probe exchange disappears from a Taylor coefficient once its
support misses the probe. Thus every ordinary increment at distance at
least the interaction range from the end is exactly a reflected density.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.Singlet Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace Matrix.Norms.Operator ComplexConjugate Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V)

variable [NeZero L] [NeZero d]

omit [NeZero d] in
lemma probe_away (i : Fin L) {k : ℕ} (hk : k ≤ i.val) :
    (0 : Fin L).rev ∉ segment i.rev k := by
  rw [mem_segment]
  rintro ⟨j,hj⟩
  have h := congrArg Fin.val hj
  rw [Fin.add_def] at h
  simp only [Fin.val_rev,Fin.val_zero,Fin.val_natCast,Nat.mod_eq_of_lt (show j.val < L by omega),
    Nat.mod_eq_of_lt (show L - (i.val+1) + j.val < L by omega)] at h
  omega

lemma reflected_pulse (i : Fin L) (hi : 0 < i.val) {n : ℕ} (hn : n+2 ≤ i.val) :
    Same n (fun t => siteHom (Fin d) (Cfg d L) (permutation Fin.revPerm
      (carry Q (Plan.segment L ordinaryPlan 1 i.val) (logarithm Q [ordinaryLetter i hi]) t)))
      (fun t => siteHom (Fin d) (Cfg d L) (Q.density i.rev n t)) := by
  have he := Q.same_longer (n := n) (m := i.val-1) i.rev (by omega) (by omega)
  have hp : Smooth (fun _ : ℝ => exchangeAt (d := d) (0 : Fin L).rev) := contDiff_const
  have hd := smooth_linear ((siteHom (Fin d) (Cfg d L)).toLinearMap.restrictScalars ℝ)
    (Q.smooth_density i.rev n)
  have hm := Q.smooth_moved i.rev (i.val-1)
  refine Same.trans (Same.of_eq ?_) (Same.trans
    ((he.left hm hd hp).right (hp.mul hm) (hp.mul hd) hp) (Same.of_eq ?_))
  · intro t
    simpa only [show i.val-(i.val-1) = 1 by omega] using
      probe_progress Q i hi (i.val-1) (by omega) t
  · intro t
    simpa only [Q.placed_zero, exchangeAt_star] using
      Q.fresh_density i.rev (0 : Fin L).rev (probe_away i hn) t 0

lemma reflected_order (i : Fin L) {n : ℕ} (hn : n+2 ≤ i.val) :
    permutation Fin.revPerm (order Q (Plan.segment L ordinaryPlan 0 (i.val+1)) n -
      order Q (Plan.segment L ordinaryPlan 0 i.val) n) = Q.densityAt n i.rev := by
  have hi : 0 < i.val := by omega
  have he : Plan.segment L ordinaryPlan 0 i.val = Plan.segment L ordinaryPlan 1 i.val := by
    rw [← Plan.segment_split L ordinaryPlan (Nat.zero_le 1) hi,
      Plan.segment_one,Plan.slot,dite_eq_right (by omega : ¬(0 < 0 ∧ 0 < L))]
    rfl
  rw [← Plan.segment_split L ordinaryPlan (Nat.zero_le i.val) (Nat.le_succ _),
    ordinary_single i hi,he,order_append,add_sub_cancel_left,map_smul,RationalSquare.densityAt]
  apply congrArg (Complex.I • ·)
  apply siteHom_injective (α := Fin d)
  let A := (siteHom (Fin d) (Cfg d L)).toLinearMap.restrictScalars ℝ
  let B := (permutation (d := d) (L := L) Fin.revPerm).toAlgHom.toLinearMap.restrictScalars ℝ
  have hc := smooth_carry Q (Plan.segment L ordinaryPlan 1 i.val)
    (smooth_log Q [ordinaryLetter i hi])
  exact (iterated_linear (A.comp B) hc n 0).symm.trans
    ((reflected_pulse Q i hi hn n le_rfl).trans
      (iterated_linear A (Q.smooth_density i.rev n) n 0))

theorem reflected_density (v : Fin N → ℝ) (x : Flows) (i : Fin L) (hi : width x ≤ i.val) :
    permutation Fin.revPerm (openTerms Q v 0 x i) = Q.flowDensity i.rev x := by
  rw [openTerms,Plan.density,neg_zero,zero_smul,zero_add,Plan.gain_eq Q ordinary_spacing,
    Plan.gain,interaction_sum,interaction_sum,← Finset.sum_sub_distrib,map_sum]
  change _ = ∑ n ∈ x.support, x n • Q.densityAt n i.rev
  refine sum_congr rfl fun n hn => ?_
  rw [← smul_sub,← Complex.coe_smul,map_smul,reflected_order Q i (width_le.mp hi n hn),
    Complex.coe_smul]

end Kpz.Yangian.BoundaryRow
