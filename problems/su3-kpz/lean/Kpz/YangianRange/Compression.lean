import Kpz.Yangian.BoundaryEstimate
import Kpz.ThermalState.MarkSplit
import Kpz.Setting.SwapTail

/-!
# Partial traces of a translate

Dropping an endpoint means taking the normalized partial trace
and identifying the remaining interval with a shorter chain.
The embedding into the trace Hilbert space makes this identification
valid even for an empty remainder.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

lemma pad_injective (h : o+m ≤ L) : Function.Injective (padL d 0 L o m) := by
  intro X Y he
  apply sub_eq_zero.mp
  rw [← ms_eq_zero,← ms_pad h,map_sub,he,sub_self,ms_zero]

lemma ptr_pad (h : o+m ≤ L) (i : Fin m) (j : Fin L) (hj : j.val = o+i.val)
    (X : Obs d m) :
    (siteMU j).ptr (padL d 0 L o m X) = padL d 0 L o m ((siteMU i).ptr X) := by
  simp only [MU.ptr,siteMU_E,map_smul,map_sum,padL_mul h,padL_loc h 0 i j hj]

def dropLeft (X : Obs d (m+1)) : Obs d m := toMat 1 m (emb 0 (m+1) X)

def dropRight (X : Obs d (m+1)) : Obs d m := toMat 0 m (emb 0 (m+1) X)

lemma ptr_left (X : Obs d (m+1)) :
    (siteMU (0:Fin (m+1))).ptr X = padL d 0 (m+1) 1 m (dropLeft X) := by
  have he : {x : ℤ | x ≠ 0} ∩ Iv 0 (m+1) = Iv 1 m := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,Iv]
    omega
  have h := EL_EL_inter {x : ℤ | x ≠ 0} (Iv 0 (m+1)) (emb 0 (m+1) X)
  rw [EL_of_mem (emb_mem 0 X),he] at h
  rw [padL_apply,dropLeft,Nat.cast_one,zero_add,emb_toMat,← h,
    ← toMat_emb 0 ((siteMU (0:Fin (m+1))).ptr X),emb_ptr,Fin.val_zero,Nat.cast_zero,add_zero]

lemma ptr_right (X : Obs d (m+1)) :
    (siteMU (Fin.last m)).ptr X = padL d 0 (m+1) 0 m (dropRight X) := by
  have he : {x : ℤ | x ≠ (m:ℤ)} ∩ Iv 0 (m+1) = Iv 0 m := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_ofPred_eq,Iv]
    omega
  have h := EL_EL_inter {x : ℤ | x ≠ (m:ℤ)} (Iv 0 (m+1)) (emb 0 (m+1) X)
  rw [EL_of_mem (emb_mem 0 X),he] at h
  rw [padL_apply,dropRight,Nat.cast_zero,add_zero,emb_toMat,← h,
    ← toMat_emb 0 ((siteMU (Fin.last m)).ptr X),emb_ptr,Fin.val_last,zero_add]

lemma dropLeft_trace (X : Obs d (m+1)) : ntr (dropLeft X) = ntr X := by
  rw [← ntr_pad (by omega : 1+m ≤ m+1),← ptr_left,ntr_ptr]

lemma dropRight_trace (X : Obs d (m+1)) : ntr (dropRight X) = ntr X := by
  rw [← ntr_pad (by omega : 0+m ≤ m+1),← ptr_right,ntr_ptr]

lemma empty_eq_zero {X : Obs d 0} (h : ntr X = 0) : X = 0 := by
  let u : Cfg d 0 := Classical.arbitrary _
  have e : X = X u u • (1:Obs d 0) := by
    ext i j
    rw [Subsingleton.elim i u,Subsingleton.elim j u,Matrix.smul_apply,Matrix.one_apply_eq,
      smul_eq_mul,mul_one]
  rw [e,ntr_smul,ntr_one,mul_one] at h
  rw [e,h,zero_smul]

end Kpz.Yangian.Range
