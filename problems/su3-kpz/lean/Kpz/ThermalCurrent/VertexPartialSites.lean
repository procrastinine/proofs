import Kpz.ThermalCurrent.VertexDifference

/-!
# Partial traces at sites untouched by a sweep

The tracial projection passes through every gate at another site,
through the insertion of a fresh register and through the trace
which removes it.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Sparse

variable {R : Gate α d} {E S U : Finset (Fin n)} {i : Fin n}
    {X : Obs d n} {Y : Joint α d n}

open Kpz.Rows.Finite

theorem jointPairwise (S : Finset (Fin n)) :
    (S : Set (Fin n)).Pairwise (Function.onFun Commute fun i => (SU (d:=d) α i).ptrL) :=
  fun _ _ _ _ hij => LinearMap.ext (MU.ptr_comm_ptr _ _ (SU_commutes hij))

def traceJoint (S : Finset (Fin n)) : Module.End ℂ (Joint α d n) :=
  S.noncommProd (fun i => (SU (d:=d) α i).ptrL) (jointPairwise S)

theorem traceJoint_empty (Y : Joint α d n) : traceJoint ∅ Y = Y := by
  rw [traceJoint,noncommProd_empty]; rfl

theorem traceJoint_insert (hi : i ∉ S) (Y : Joint α d n) :
    traceJoint (insert i S) Y = (SU α i).ptr (traceJoint S Y) := by
  rw [traceJoint,noncommProd_insert_of_notMem _ _ _ _ hi]; rfl

theorem traceJoint_insert' (hi : i ∉ S) (Y : Joint α d n) :
    traceJoint (insert i S) Y = traceJoint S ((SU α i).ptr Y) := by
  rw [traceJoint,noncommProd_insert_of_notMem' _ _ _ _ hi]; rfl

theorem traceSites_union (h : Disjoint S U) (X : Obs d n) :
    traceSites (S ∪ U) X = traceSites S (traceSites U X) := by
  induction S using Finset.induction_on with
  | empty => rw [empty_union, traceSites_empty]
  | @insert a S ha ih =>
    obtain ⟨hn,hd⟩ := disjoint_insert_left.mp h
    rw [insert_union,traceSites_insert (by simp [ha,hn]),traceSites_insert ha,ih hd]

theorem single_ptrA (i : Fin n) (Y : Joint α d n) :
    (siteMU i).ptr (ptrA Y) = ptrA ((SU α i).ptr Y) := by
  simp only [MU.ptr,← ptrAL_apply,map_smul,map_sum,SU_E,siteMU_E]
  simp only [ptrAL_apply,ptrA_mul_siteHom,ptrA_siteHom_mul]

theorem traceSites_ptrA (S : Finset (Fin n)) (Y : Joint α d n) :
    traceSites S (ptrA Y) = ptrA (traceJoint S Y) := by
  induction S using Finset.induction_on with
  | empty => rw [traceSites_empty,traceJoint_empty]
  | @insert a S ha ih => rw [traceSites_insert ha, traceJoint_insert ha,ih,single_ptrA]

theorem single_pass [NeZero d] (h : i ∉ E) (R : Gate α d) (Y : Joint α d n) :
    (SU α i).ptr (pass R E Y) = pass R E ((SU α i).ptr Y) := by
  induction E using Finset.induction_on_min with
  | empty => rw [pass_empty,pass_empty]
  | insert a E ha ih =>
    simp only [mem_insert,not_or] at h
    obtain ⟨h₁,h₂⟩ := R.SU_comm_Rg h.1
    rw [pass_next R ha,pass_next R ha,MU.ptr_mul_right _ h₁,MU.ptr_mul_left _ h₂,ih h.2]

theorem traceJoint_pass [NeZero d] (h : Disjoint S E) (R : Gate α d) (Y : Joint α d n) :
    traceJoint S (pass R E Y) = pass R E (traceJoint S Y) := by
  induction S using Finset.induction_on with
  | empty => rw [traceJoint_empty,traceJoint_empty]
  | @insert a S ha ih =>
    obtain ⟨hn,hd⟩ := disjoint_insert_left.mp h
    rw [traceJoint_insert ha,traceJoint_insert ha,ih hd,single_pass hn]

theorem traceJoint_site (S : Finset (Fin n)) (X : Obs d n) :
    traceJoint S (siteHom α _ X) = siteHom α _ (traceSites S X) := by
  induction S using Finset.induction_on with
  | empty => rw [traceJoint_empty,traceSites_empty]
  | @insert a S ha ih =>
    rw [traceJoint_insert ha,traceSites_insert ha, ih, SU, MU.ptr_map]

theorem traceSites_sweep [NeZero d] (h : Disjoint S E) (R : Gate α d) (X : Obs d n) :
    traceSites S (sweep R E X) = sweep R E (traceSites S X) := by
  rw [sweep_pass,sweep_pass,traceSites_ptrA,traceJoint_pass h,traceJoint_site]

end Sparse
end Kpz.ThermalCurrent
