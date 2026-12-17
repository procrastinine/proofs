import Kpz.YangianRange.CrossingGerm
import Kpz.YangianRange.LocalVariation
import Kpz.YangianRange.SpinPad

/-!
# Traces of overlapping row insertions

Take the physical trace of a joint matrix, leaving the auxiliary
matrix intact. A product on disjoint intervals factors. Inserting
a total spin differentiates that product, since every site belongs
to just one interval.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalTransport.Auxiliary Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

open Periodic Block Row

variable {N d m n L o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

abbrev aux (m : ℕ) := auxHom (Fin d) (Cfg d m)

def cut (R : Two d) : register d m →ₗ[ℂ] register d (m+1) where
  toFun X := pad (m+1) 1 X * thA 0 R - thA (Fin.last m) R * pad (m+1) 0 X
  map_add' X Y := by rw [map_add,map_add,Matrix.add_mul,Matrix.mul_add,add_sub_add_comm]
  map_smul' z X := by
    rw [map_smul,map_smul,smul_mul_assoc,mul_smul_comm,smul_sub,RingHom.id_apply]

lemma cut_apply (R : Two d) (X : register d m) :
    cut R X = pad (m+1) 1 X * thA 0 R - thA (Fin.last m) R * pad (m+1) 0 X := rfl

lemma cut_one (X : register d m) :
    cut 1 X = pad (m+1) 1 X - pad (m+1) 0 X := by
  rw [cut_apply,map_one,map_one,Matrix.one_mul,Matrix.mul_one]

omit [NeZero d] in
lemma tr_block {ι : Type} [Fintype ι] (X : PairM (Fin d) ι) (a b : Fin d) :
    trR X a b = ntr (block a b X) := rfl

omit [NeZero d] in
lemma tr_phys {ι : Type} [Fintype ι] [DecidableEq ι] (X : PairM (Fin d) ι)
    (C : Mat ι) (a b : Fin d) : trR (siteHom (Fin d) _ C * X) a b =
    ntr (C * block a b X) := by
  rw [tr_block,block_mul]
  simp only [block_site,Matrix.one_apply,ite_smul,one_smul,zero_smul,
    ite_mul,Matrix.zero_mul,sum_ite_eq,mem_univ,ite_true]

omit [NeZero d] in
lemma phys_cycle {ι : Type} [Fintype ι] [DecidableEq ι] (X : PairM (Fin d) ι)
    (Z : Mat ι) : trR (siteHom (Fin d) _ Z * X) = trR (X * siteHom (Fin d) _ Z) :=
  trR_one_kron_comm Z X

lemma tr_aux (T : One d) : trR (aux m T) = T := by
  rw [aux,auxHom_apply,trR_kron,ntr_one,one_smul]

lemma tr_pad (X : register d m) (h : o+m ≤ n) : trR (pad n o X) = trR X := by
  ext a b
  rw [tr_block,block_pad,ntr_pad h,tr_block]

lemma block_cut_one (X : register d m) (a b : Fin d) :
    block a b (cut 1 X) = coboundary d m (block a b X) := by
  rw [cut_one,map_sub,block_pad,block_pad]
  rfl

lemma cut_kernel {X : register d m} (hx : cut 1 X = 0) : X = aux m (trR X) := by
  apply ext_blocks
  intro a b
  have hh := block_cut_one X a b
  rw [hx,map_zero] at hh
  rw [aux,block_aux,tr_block]
  apply sub_eq_zero.mp
  apply centered_unique
  · rw [ntr_sub,ntr_smul,ntr_one,mul_one,sub_self]
  rw [map_sub,map_smul,show coboundary d m (1:Obs d m) = 0 by
    rw [coboundary_apply,prefixPad,suffixPad,padL_one,padL_one,sub_self],
    hh.symm,smul_zero,sub_zero]

lemma trace_left (X : register d m) (R : Two d) :
    trR (pad (m+1) 1 X * thA 0 R) = trR X * trR R := by
  ext a b
  rw [tr_block,block_mul,ntr_sum,Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  change ntr (block a k (pad (m+1) 1 X) * loc (0:Fin (m+1)) (block k b R)) = _
  rw [block_pad,ntr_mul_comm,ntr_separate ((loc_before (0:Fin (m+1)) (block k b R)).weaken (show (0:Fin (m+1)).val+1 ≤ 1 by simp)) (pad_after (block a k X)),
    ntr_loc,ntr_pad (by omega),tr_block,tr_block,mul_comm]

lemma trace_right (X : register d m) (R : Two d) :
    trR (thA (Fin.last m) R * pad (m+1) 0 X) = trR R * trR X := by
  ext a b
  rw [tr_block,block_mul,ntr_sum,Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  change ntr (loc (Fin.last m) (block a k R) * block k b (pad (m+1) 0 X)) = _
  rw [block_pad,ntr_mul_comm,ntr_separate (prefix_before (block k b X)) (loc_after (Fin.last m) (block a k R)),
    ntr_loc,ntr_pad (by omega),tr_block,tr_block,mul_comm]

lemma trace_cut (X : register d m) (R : Two d) :
    trR (cut R X) = adM (trR X) (trR R) := by
  rw [cut_apply,trR_sub,trace_left,trace_right,ad_apply]


lemma spin_head (m : ℕ) (q : One d) :
    sumSpin q (m+1) = suffixPad (sumSpin q m) + loc 0 q := by
  unfold sumSpin suffixPad
  rw [Fin.sum_univ_succ,map_sum,add_comm (loc _ q)]
  exact congrArg (· + loc (0:Fin (m+1)) q) (sum_congr rfl fun i _ =>
    (padL_loc (by omega : 1+m ≤ m+1) 0 i i.succ (by simp [add_comm]) q).symm)

lemma spin_last (m : ℕ) (q : One d) :
    sumSpin q (m+1) = prefixPad (sumSpin q m) + loc (Fin.last m) q := by
  unfold sumSpin prefixPad
  rw [Fin.sum_univ_castSucc,map_sum]
  exact congrArg (· + loc (Fin.last m) q) (sum_congr rfl fun i _ =>
    (padL_loc (by omega : 0+m ≤ m+1) 0 i i.castSucc (by simp) q).symm)

end Kpz.Yangian.Range.Crossing
