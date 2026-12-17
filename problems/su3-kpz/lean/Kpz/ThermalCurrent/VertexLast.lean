import Kpz.ThermalCurrent.VertexPartialSites
import Kpz.ThermalCurrent.VertexLeibniz

/-!
# Processing the greatest selected site first

At a marked site the finite difference replaces conjugation by the
difference between conjugation and the identity. A projection on
this site can then be applied before the rest of the sweep.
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

def localPass (R : Gate α d) (i : Fin n) (Y : Joint α d n) :=
  (R.Rg i)ᴴ * Y * R.Rg i

theorem pass_last (R : Gate α d) (hi : ∀ j ∈ E, j < i) (Y : Joint α d n) :
    pass R (insert i E) Y = pass R E (localPass R i Y) := by
  induction E using Finset.induction_on_min with
  | empty =>
    rw [pass_next R (by simp : ∀ j ∈ (∅ : Finset (Fin n)), i < j),pass_empty,pass_empty]
    rfl
  | insert a E ha ih =>
    have h : ∀ j ∈ insert i E, a < j := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact hi a (mem_insert_self ..)
      · exact ha _ hj
    rw [insert_comm,pass_next R h,ih (fun j hj => hi _ (mem_insert_of_mem hj)),pass_next R ha]

theorem constant_last (R : Gate α d) (hi : ∀ j ∈ E ∪ S, j < i) (Y : Joint α d n) :
    mixed (insert i E) S (pass R) Y = mixed E S (pass R) (localPass R i Y) := by
  rw [mixed_apply,mixed_apply]
  unfold mixed
  refine Finset.sum_congr rfl fun A hA => ?_
  dsimp only
  rw [insert_union,pass_last R (fun j hj =>
    hi j ((union_subset_union (subset_refl _) (mem_powerset.mp hA)) hj))]

theorem marked_last (R : Gate α d) (hi : ∀ j ∈ E ∪ S, j < i) (Y : Joint α d n) :
    mixed E (insert i S) (pass R) Y = mixed E S (pass R) (vertexDelta R i Y) := by
  have hn : i ∉ S := fun h => (hi i (mem_union_right _ h)).false
  rw [mixed_insert E hn,LinearMap.sub_apply,constant_last R hi,vertexDelta_apply,map_sub]
  rfl

theorem mixed_sweep (R : Gate α d) (E S : Finset (Fin n)) (X : Obs d n) :
    mixed E S (sweep R) X = ptrA (mixed E S (pass R) (siteHom α _ X)) := by
  rw [mixed_apply,mixed_apply,← ptrAL_apply,mixed_map]
  rfl

variable [NeZero d]

theorem single_mixed (hi : i ∉ E ∪ S) (R : Gate α d) (Y : Joint α d n) :
    (SU α i).ptr (mixed E S (pass R) Y) = mixed E S (pass R) ((SU α i).ptr Y) := by
  rw [mixed_apply,mixed_apply,← MU.ptrL_apply,mixed_map]
  unfold mixed
  refine Finset.sum_congr rfl fun A hA => ?_
  dsimp only
  rw [MU.ptrL_apply,single_pass (notMem_mono
    (union_subset_union (subset_refl E) (mem_powerset.mp hA)) hi)]

theorem traced_last (R : Gate α d) (hi : ∀ j ∈ E ∪ S, j < i) (hu : i ∉ U)
    (Y : Joint α d n) :
    traceJoint (insert i U) (mixed E (insert i S) (pass R) Y) =
      traceJoint U (mixed E S (pass R) ((SU α i).ptr (vertexDelta R i Y))) := by
  have hn : i ∉ E ∪ S := fun h => (hi i h).false
  rw [traceJoint_insert' hu,marked_last R hi,single_mixed hn]

variable [Nonempty α]

theorem pass_bound (R : Gate α d) (E : Finset (Fin n)) (Y : Joint α d n) :
    ‖pass R E Y‖ ≤ ‖Y‖ := by
  induction E using Finset.induction_on_min with
  | empty => rw [pass_empty]
  | insert i E hi ih =>
    rw [pass_next R hi]
    exact (Turn.sandwich_norm (R.Rg_unitary i).1 _).trans ih

theorem sweep_bound (R : Gate α d) (E : Finset (Fin n)) (X : Obs d n) :
    ‖sweep R E X‖ ≤ ‖X‖ := by
  rw [sweep_pass]
  exact (norm_ptrA _).trans ((pass_bound _ _ _).trans (norm_siteHom _ _))

end Sparse
end Kpz.ThermalCurrent
