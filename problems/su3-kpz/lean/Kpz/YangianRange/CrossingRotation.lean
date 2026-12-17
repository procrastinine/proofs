import Kpz.YangianRange.CrossingProjection
import Kpz.YangianEnergy.Invariance

/-!
# Rotations of a row insertion

Conjugating each physical spin and the auxiliary spin acts on an
embedded insertion by the same rotation in the smaller interval.
Thus both the difference of insertions and the trace projection
respect the symmetry of the gate.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalTransport.Auxiliary Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

open Periodic Block Row

variable {N d m n L o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {R : Two d}

omit [NeZero d] in
lemma ad_sum (U W X : register d m) : adM (U+W) X = adM U X + adM W X := by
  rw [ad_apply,ad_apply,ad_apply,Matrix.add_mul,Matrix.mul_add]
  abel

lemma aux_ad_pad (h : o+m ≤ n) (q : One d) (X : register d m) :
    adM (aux n q) (pad n o X) = pad n o (adM (aux m q) X) := by
  rw [ad_apply,ad_apply,map_sub,pad_mul _ _ h,pad_mul _ _ h,aux,pad_aux]

omit [NeZero d] in
lemma block_left (T : Obs d m) (X : register d m) (a b : Fin d) :
    block a b (phys T * X) = T * block a b X := by
  rw [block_mul]
  simp only [phys,block_site,Matrix.one_apply,ite_smul,one_smul,zero_smul,
    ite_mul,Matrix.zero_mul,sum_ite_eq,mem_univ,ite_true]

omit [NeZero d] in
lemma block_right (T : Obs d m) (X : register d m) (a b : Fin d) :
    block a b (X * phys T) = block a b X * T := by
  rw [block_mul]
  simp only [phys,block_site,Matrix.one_apply,ite_smul,one_smul,zero_smul,
    mul_ite,Matrix.mul_zero,sum_ite_eq',mem_univ,ite_true]

omit [NeZero d] in
lemma block_ad (T : Obs d m) (X : register d m) (a b : Fin d) :
    block a b (adM (phys T) X) = adM T (block a b X) := by
  rw [ad_apply,map_sub,block_left,block_right,ad_apply]

lemma joint_ad_pad (h : o+m ≤ n) (q : One d) (X : register d m) :
    adM (jointCharge (L:=n) q) (pad n o X) = pad n o (adM (jointCharge q) X) := by
  change adM (aux n q + phys (sumSpin q n)) _ =
    pad n o (adM (aux m q + phys (sumSpin q m)) X)
  rw [ad_sum,ad_sum,aux_ad_pad h,map_add]
  refine congrArg (_+·) (ext_blocks fun a b => ?_)
  rw [block_ad,block_pad,sumSpin_ad h,block_pad,block_ad]

omit [NeZero d] in
lemma aux_mean (q : One d) (X : register d m) :
    trR (adM (aux m q) X) = adM q (trR X) := by
  rw [ad_apply,trR_sub,aux,auxHom_apply,trR_kron_mul,trR_mul_kron,ad_apply]

omit [NeZero d] in
lemma joint_mean (q : One d) (X : register d m) :
    trR (adM (jointCharge q) X) = adM q (trR X) := by
  change trR (adM (aux m q + phys (sumSpin q m)) X) = _
  rw [ad_sum,trR_add,aux_mean,tr_commutes,add_zero]

lemma aux_lift (q : One d) (X : register d (m+1)) :
    lift d m (adM (aux (m+1) q) X) = adM (aux m q) (lift d m X) := by
  refine lift_ad _ _ (fun Z => ?_) (fun Z hz => ?_) _
  · rw [cut_one,map_sub,aux_ad_pad (by omega),aux_ad_pad (by omega),cut_one]
  rw [aux_mean,hz,map_zero]

lemma joint_lift (q : One d) (X : register d (m+1)) :
    lift d m (adM (jointCharge q) X) = adM (jointCharge q) (lift d m X) := by
  refine lift_ad _ _ (fun Z => ?_) (fun Z hz => ?_) _
  · rw [cut_one,map_sub,joint_ad_pad (by omega),joint_ad_pad (by omega),cut_one]
  rw [joint_mean,hz,map_zero]

lemma joint_cut (hr : Conserves V R) (a : Fin N) (X : register d m) :
    adM (jointCharge (V.T a)) (cut R X) = cut R (adM (jointCharge (V.T a)) X) := by
  have h (i : Fin (m+1)) := joint_commutes (hr a).symm i
  rw [cut_apply,map_sub,ad_mul,ad_mul,joint_ad_pad (by omega),joint_ad_pad (by omega),
    ad_eq_zero (h _).eq,ad_eq_zero (h _).eq,Matrix.mul_zero,Matrix.zero_mul,
    add_zero,zero_add,cut_apply]

def Symmetric (V : Rep G (Fin d)) (X : register d m) : Prop :=
  ∀ a, Commute (jointCharge (V.T a)) X

omit [NeZero d] in
lemma Symmetric.mean {X : register d m} (hx : Symmetric V X) : ∃ c : ℂ, trR X = c • 1 := by
  apply V.irred
  intro a
  have h := joint_mean (V.T a) X
  rw [ad_eq_zero (hx a).eq,trR_zero] at h
  exact (sub_eq_zero.mp h.symm).symm

omit [NeZero d] in
lemma Symmetric.phys {Y : Obs d m} (hy : SpinInvariant V Y) :
    Symmetric V (Row.phys Y) := fun a =>
  (show Commute (aux m (V.T a)) (Row.phys Y) from aux_site_comm _ _).add_left
    ((hy a).symm.map (siteHom (Fin d) _))

end Kpz.Yangian.Range.Crossing
