import Kpz.YangianRange.Detect
import Kpz.YangianRange.Reconstruction

/-!
# Injectivity of attaching a bond

An attached bond determines the part of the density with zero trace at
the point of attachment. Pairing the extra site against spin matrices
recovers all infinitesimal rotations at that point.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {h : Obs d 2} {b : ℂ} {A B : Obs d (m+1)}

theorem Detects.cancel_zero (hd : Detects V h b)
    (hl : (siteMU (0 : Fin (m+1))).ptr A = 0) (he : dLeft h m A = 0) : A = 0 := by
  have hx (a : Fin N) : adM (loc 0 (V.T a)) A = 0 := by
    have hb := hd.left.probe A a
    rw [he,Matrix.zero_mul,MU.ptr_zero] at hb
    apply pad_injective (d:=d) (L:=m+2) (o:=1) (by omega)
    rw [map_zero]
    exact (smul_eq_zero.mp hb.symm).resolve_left hd.ne
  exact (MU.ptr_of_comm _ (local_central hx)).symm.trans hl

theorem Detects.cancel (hd : Detects V h b)
    (ha : (siteMU (0 : Fin (m+1))).ptr A = 0)
    (hb : (siteMU (0 : Fin (m+1))).ptr B = 0)
    (he : dLeft h m A = dLeft h m B) : A = B := by
  apply sub_eq_zero.mp
  apply hd.cancel_zero
  · rw [MU.ptr_sub,ha,hb,sub_self]
  · rw [map_sub,he,sub_self]

lemma dLeft_occupied (h : Obs d 2) (A : Obs d (m+1)) :
    dLeft h m (occupied 0 A) = dLeft h m A := by
  rw [occupied_apply,map_sub,ptr_left,dLeft_apply h (padL _ _ _ _ _ _),
    suffixPad,pad_nested (by omega) (by omega),
    ad_eq_zero (commute_separate (pad_before _) (pad_after _)).eq,sub_zero]

lemma dLeft_last (hm : 1 ≤ m) (h : Obs d 2) (A : Obs d (m+1)) :
    (siteMU (Fin.last (m+1))).ptr (dLeft h m A) =
      dLeft h m ((siteMU (Fin.last m)).ptr A) := by
  have hc : (siteMU (Fin.last (m+1))).Comm (padL d 0 (m+2) 0 2 h) :=
    pad_before _ _ (by simp; omega)
  rw [dLeft_apply,dLeft_apply,ptr_ad_left hc,suffixPad,suffixPad,
    ptr_pad (by omega) (Fin.last m) _ (by simp [add_comm])]

lemma Detects.full (hm : 1 ≤ m) (hd : Detects V h b)
    (hl : (siteMU (0 : Fin (m+1))).ptr A = 0) (hf : Full (dLeft h m A)) : Full A := by
  refine ⟨hl,hd.cancel_zero ?_ ?_⟩
  · rw [MU.ptr_comm_ptr _ _ (siteMU_commutes (by simp; omega)),hl,MU.ptr_zero]
  · rw [← dLeft_last hm,hf.right]

lemma Detects.invariant (hd : Detects V h b) (hh : SpinInvariant V h)
    (hl : (siteMU (0 : Fin (m+1))).ptr A = 0) (hs : SpinInvariant V (dLeft h m A)) :
    SpinInvariant V A := by
  intro a
  apply Commute.symm
  apply sub_eq_zero.mp
  change adM (sumSpin (V.T a) (m+1)) A = 0
  apply hd.cancel_zero
  · rw [← Kpz.ThermalCurrent.Sparse.trace_generator,hl,map_zero]
  rw [← dLeft_covariant hh,ad_eq_zero (hs a).symm.eq]

lemma Detects.descend (hm : 1 ≤ m) (hd : Detects V h b)
    (hh : Full h) (ha : Full A) (hz : Balanced h (dLeft h m A)) : Balanced h A := by
  apply hd.cancel (dLeft_ptr hh A) (dRight_full hm hh ha).left
  rw [dLeft_right hm]
  exact hz

end Kpz.Yangian.Range
