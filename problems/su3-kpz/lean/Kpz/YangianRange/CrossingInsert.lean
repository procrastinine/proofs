import Kpz.YangianRange.CrossingBack

/-!
# A simultaneous insertion and the derivative of crossing

Commuting a physical matrix through the two rows gives zero after
taking the auxiliary trace. If the insertion is an endpoint
difference, the same operation instead gives an explicit difference
of two shorter traces.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalTransport.Auxiliary Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

open Periodic Block Row

variable {N d m n L o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

def changeTrace (M W X Y : register d m) : Tests d m :=
  channel X W - channel M (W * Y * W)

omit [NeZero d] in
lemma change_apply (M W X Y : register d m) (U : One d) :
    changeTrace M W X Y U = channel X W U - channel M (W * Y * W) U := rfl

omit [NeZero d] in
lemma change_sub (M W X X' Y Y' : register d m) :
    changeTrace M W (X-X') (Y-Y') = changeTrace M W X Y - changeTrace M W X' Y' := by
  apply LinearMap.ext
  intro U
  simp only [LinearMap.sub_apply,change_apply,channel_apply,sandwich,Matrix.sub_mul,Matrix.mul_sub,
    map_sub]
  abel

omit [NeZero d] in
lemma change_ad {M T W : register d m} {c : ℂ} (hu : W * T = 1) (hv : T * W = 1)
    (hc : ∀ U, channel M W U = (ntr U * c) • 1) (A : Obs d m) :
    changeTrace M W (adM (phys A) M) (adM (phys A) T) = 0 := by
  have hy : W * adM (phys A) T * W = -adM (phys A) W := by
    rw [ad_apply,ad_apply,Matrix.mul_sub,Matrix.sub_mul,← mul_assoc W T,hu,one_mul,
      ← mul_assoc W (phys A),mul_assoc _ T W,hv,mul_one,neg_sub]
  apply LinearMap.ext
  intro U
  have he : adM (phys A) (aux m U) = 0 := ad_eq_zero (aux_site_comm U A).symm
  have hh : adM (phys A) (sandwich M W U) =
      sandwich (adM (phys A) M) W U - sandwich M (W * adM (phys A) T * W) U := by
    rw [hy,sandwich,sandwich,sandwich,ad_mul,ad_mul,he,Matrix.mul_zero,add_zero,
      Matrix.mul_neg,sub_neg_eq_add]
  rw [change_apply,channel_apply,channel_apply,← map_sub,← hh,ad_apply,map_sub,
    ptrAL_apply,ptrAL_apply,phys,ptrA_siteHom_mul,ptrA_mul_siteHom,← ptrAL_apply,
    ← channel_apply,hc,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,sub_self]
  rfl

variable {R T W : Two d} {c : ℂ}

lemma change_first (hv : T * W = 1) (X Y : register d m) (U : One d) :
    changeTrace (run R (m+1)) (back W (m+1))
        (pad (m+1) 1 X * thA 0 R) (pad (m+1) 1 Y * thA 0 T) U =
      route R W U (changeTrace (run R m) (back W m) X Y) := by
  have he : back W (m+1) * (pad (m+1) 1 Y * thA 0 T) * back W (m+1) =
      thA 0 W * pad (m+1) 1 (back W m * Y * back W m) := by
    rw [back_first,pad_mul _ _ (by omega),pad_mul _ _ (by omega)]
    simp only [mul_assoc,← mul_assoc (thA _ T) (thA _ W),← map_mul (thA _),hv,map_one,one_mul]
  rw [change_apply,he,run_first,back_first,channel_first,channel_first,changeTrace,map_sub]

lemma change_last (hu : W * T = 1) (h : ∀ U, channel R W U = (ntr U * c) • 1)
    (X Y : register d m) (U : One d) :
    changeTrace (run R (m+1)) (back W (m+1))
        (thA (Fin.last m) R * pad (m+1) 0 X) (thA (Fin.last m) T * pad (m+1) 0 Y) U =
      c • prefixPad (changeTrace (run R m) (back W m) X Y U) := by
  have he : back W (m+1) * (thA (Fin.last m) T * pad (m+1) 0 Y) * back W (m+1) =
      pad (m+1) 0 (back W m * Y * back W m) * thA (Fin.last m) W := by
    rw [back_last,pad_mul _ _ (by omega),pad_mul _ _ (by omega)]
    simp only [mul_assoc,← mul_assoc (thA _ W) (thA _ T),← map_mul (thA _),hu,map_one,one_mul]
  rw [change_apply,he,run_last,back_last,channel_last h,channel_last h,change_apply]
  simp only [prefixPad,map_sub,smul_sub]

def ends (R W : Two d) (c : ℂ) (U : One d) : Tests d m →ₗ[ℂ] Obs d (m+1) where
  toFun C := c • prefixPad (C U) - route R W U C
  map_add' C D := by
    simp only [LinearMap.add_apply,prefixPad,map_add,smul_add]
    abel
  map_smul' z C := by
    simp only [LinearMap.smul_apply,prefixPad,map_smul,RingHom.id_apply,smul_sub,smul_comm c z]

lemma ends_apply (R W : Two d) (c : ℂ) (U : One d) (C : Tests d m) :
    ends R W c U C = c • prefixPad (C U) - route R W U C := rfl

lemma ends_one (U : One d) (C : Tests d m) :
    ends 1 1 1 U C = -coboundary d m (C U) := by
  rw [ends_apply,one_smul,route_one,coboundary_apply,neg_sub]

lemma ends_error (hr : T * W = 1 ∧ W * T = 1)
    (h : ∀ U, channel R W U = (ntr U * c) • 1)
    (A : Obs d (m+1)) (X Y : register d m) (U : One d) :
    changeTrace (run R (m+1)) (back W (m+1))
      (adM (phys A) (run R (m+1)) - cut R X)
      (adM (phys A) (run T (m+1)) - cut T Y) U =
      ends R W c U (changeTrace (run R m) (back W m) X Y) := by
  rw [change_sub,change_ad (back_run hr.2 _) (run_back hr.1 _) (row_contract h _),
    cut_apply,cut_apply,change_sub,zero_sub,neg_sub,LinearMap.sub_apply,change_first hr.1,
    change_last hr.2 h,ends_apply]


def removeMean (C : Tests d m) : Tests d m :=
  C - ntr (C 1) • channel 1 1

omit [NeZero d] in
lemma remove_apply (C : Tests d m) (U : One d) :
    removeMean C U = C U - ntr (C 1) • (ntr U • (1 : Obs d m)) := by
  rw [removeMean,LinearMap.sub_apply,LinearMap.smul_apply,unit_channel]

lemma ends_remove (h : ∀ U, channel R W U = (ntr U * c) • 1) (C : Tests d m) (U : One d) :
    ends R W c U (removeMean C) = ends R W c U C := by
  have hs : ends R W c U (channel (1:register d m) 1) = 0 := by
    rw [ends_apply,route_scalar h,sub_self]
  rw [removeMean,map_sub,map_smul,hs,smul_zero,sub_zero]

omit [NeZero d] in
lemma channel_trace {M W : register d m} (hm : Symmetric V M) (hw : Symmetric V W)
    (a : Fin N) (U : One d) : ntr (channel M W (adM (V.T a) U)) = 0 := by
  rw [← covariance (Y:=sumSpin (V.T a) m) (hm a).symm (hw a).symm,ad_apply,ntr_sub,
    ntr_mul_comm,sub_self]

lemma change_center {M W X Y : register d m}
    (hm : Symmetric V M) (hw : Symmetric V W) (hx : Symmetric V X) (hy : Symmetric V Y)
    (U : One d) : ntr (removeMean (changeTrace M W X Y) U) = 0 := by
  let C := changeTrace M W X Y
  let f := (ntrL _).comp (removeMean C)
  have h (T : One d) : f T = ntr (C T) - ntr (C 1) * ntr T := by
    rw [LinearMap.comp_apply,ntrL_apply,remove_apply,ntr_sub,ntr_smul,ntr_smul,ntr_one,mul_one]
  have h' : Symmetric V (W * Y * W) := fun a => ((hw a).mul_right (hy a)).mul_right (hw a)
  apply dual_zero_of_ad V f (by rw [h,ntr_one,mul_one,sub_self]) _ U
  intro a T
  rw [h,change_apply,ntr_sub,channel_trace hx hw,channel_trace hm h',ad_apply,
    ntr_sub,ntr_mul_comm,sub_self,sub_self,mul_zero,sub_zero]

end Kpz.Yangian.Range.Crossing
