import Kpz.YangianRange.Top

/-!
# Adding a bond to a density at either end

The two linear maps increase the width by one site. When the bond
and density have zero endpoint traces, their images have the same
property, since each new endpoint occurs in just one factor.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

def dLeft (h : Obs d 2) (n : ℕ) : Obs d (n+1) →ₗ[ℂ] Obs d (n+2) :=
  (adM (padL d 0 (n+2) 0 2 h)).comp (padL d 0 (n+2) 1 (n+1))

def dRight (h : Obs d 2) (n : ℕ) : Obs d (n+1) →ₗ[ℂ] Obs d (n+2) :=
  -((adM (padL d 0 (n+2) n 2 h)).comp (padL d 0 (n+2) 0 (n+1)))

def Balanced (h : Obs d 2) (A : Obs d (m+1)) : Prop :=
  dLeft h m A = dRight h m A

variable {h : Obs d 2} {A : Obs d (m+1)}

lemma dLeft_apply (h : Obs d 2) (A : Obs d (m+1)) :
    dLeft h m A = adM (padL d 0 (m+2) 0 2 h) (suffixPad A) := rfl

lemma dRight_apply (h : Obs d 2) (A : Obs d (m+1)) :
    dRight h m A = -adM (padL d 0 (m+2) m 2 h) (prefixPad A) := rfl

omit [NeZero d] in
lemma ptr_ad_left {i : Fin L} {X : Obs d L} (h : (siteMU i).Comm X) (Y : Obs d L) :
    (siteMU i).ptr (adM X Y) = adM X ((siteMU i).ptr Y) := by
  rw [ad_apply,ad_apply,MU.ptr_sub,MU.ptr_mul_left _ h,MU.ptr_mul_right _ h]

omit [NeZero d] in
lemma ptr_ad_right {i : Fin L} {Y : Obs d L} (h : (siteMU i).Comm Y) (X : Obs d L) :
    (siteMU i).ptr (adM X Y) = adM ((siteMU i).ptr X) Y := by
  rw [ad_apply,ad_apply,MU.ptr_sub,MU.ptr_mul_left _ h,MU.ptr_mul_right _ h]

lemma dLeft_ptr (hh : Full h) (A : Obs d (m+1)) :
    (siteMU (0:Fin (m+2))).ptr (dLeft h m A) = 0 := by
  rw [dLeft_apply,suffixPad,ptr_ad_right ((pad_after A) _ (by simp : (0:Fin (m+2)).val < 1)),
    ptr_pad (by omega) 0 _ (by simp),hh.left,map_zero,ad_apply,Matrix.zero_mul,
    Matrix.mul_zero,sub_zero]

lemma dRight_ptr (hh : Full h) (A : Obs d (m+1)) :
    (siteMU (Fin.last (m+1))).ptr (dRight h m A) = 0 := by
  rw [dRight_apply,prefixPad,MU.ptr_neg,ptr_ad_right ((pad_before A) _ (by
      simp : 0+(m+1) ≤ (Fin.last (m+1)).val)),ptr_pad (by omega) (Fin.last 1) _ (by simp),
    hh.right,map_zero,ad_apply,Matrix.zero_mul,Matrix.mul_zero,sub_zero,neg_zero]

lemma dLeft_full (hm : 1 ≤ m) (hh : Full h) (ha : Full A) : Full (dLeft h m A) := by
  refine ⟨dLeft_ptr hh A,?_⟩
  have hq : (siteMU (Fin.last (m+1))).Comm (padL d 0 (m+2) 0 2 h) :=
    pad_before h _ (by simp; omega)
  rw [dLeft_apply,suffixPad,ptr_ad_left hq,ptr_pad (by omega) (Fin.last m) _ (by
    simp [add_comm]),ha.right,map_zero,map_zero]

lemma dRight_full (hm : 1 ≤ m) (hh : Full h) (ha : Full A) : Full (dRight h m A) := by
  refine ⟨?_,dRight_ptr hh A⟩
  have hq : (siteMU (0:Fin (m+2))).Comm (padL d 0 (m+2) m 2 h) :=
    pad_after h _ (by simp; omega)
  rw [dRight_apply,prefixPad,MU.ptr_neg,ptr_ad_left hq,ptr_pad (by omega) 0 _ (by simp),
    ha.left,map_zero,map_zero,neg_zero]

theorem dLeft_right_mixed (hm : 1 ≤ m) (h k : Obs d 2) (A : Obs d (m+1)) :
    dLeft h (m+1) (dRight k m A) = dRight k (m+1) (dLeft h m A) := by
  have hc : Commute (padL d 0 (m+3) 0 2 h) (padL d 0 (m+3) (m+1) 2 k) :=
    commute_separate (pad_before _) ((pad_after _).weaken (by omega))
  rw [dLeft_apply,dRight_apply,dRight_apply,dLeft_apply]
  unfold prefixPad suffixPad
  rw [map_neg,map_neg,← pad_ad (by omega),← pad_ad (by omega),
    pad_nested (by omega) (by omega),pad_nested (by omega) (by omega),
    pad_nested (by omega) (by omega),pad_nested (by omega) (by omega),
    zero_add,zero_add,show 1+m = m+1 by omega,ad_comm hc.eq]

theorem dLeft_right (hm : 1 ≤ m) (h : Obs d 2) (A : Obs d (m+1)) :
    dLeft h (m+1) (dRight h m A) = dRight h (m+1) (dLeft h m A) :=
  dLeft_right_mixed hm h h A

lemma dLeft_covariant (hh : SpinInvariant V h) (a : Fin N) (A : Obs d (m+1)) :
    adM (sumSpin (V.T a) (m+2)) (dLeft h m A) =
      dLeft h m (adM (sumSpin (V.T a) (m+1)) A) := by
  rw [dLeft_apply,dLeft_apply,suffixPad,ad_comm ((pad_invariant (o:=0) (L:=m+2)
    (by omega) hh a).symm.eq),sumSpin_ad (by omega)]

lemma dLeft_spin (hh : SpinInvariant V h) (ha : SpinInvariant V A) :
    SpinInvariant V (dLeft h m A) := by
  intro a
  apply Commute.symm
  rw [commute_iff_eq,← sub_eq_zero,← ad_apply,dLeft_covariant hh,ad_eq_zero (ha a).symm.eq,
    map_zero]

lemma balanced_bond (h : Obs d 2) : Balanced h h := by
  rw [Balanced,dLeft_apply,dRight_apply,suffixPad,prefixPad,ad_apply,ad_apply]
  abel

lemma Balanced.lift (hm : 1 ≤ m) (ha : Balanced h A) : Balanced h (dLeft h m A) :=
  (congrArg (dLeft h (m+1)) (show dLeft h m A = dRight h m A from ha)).trans
    (dLeft_right hm h A)

end Kpz.Yangian.Range
