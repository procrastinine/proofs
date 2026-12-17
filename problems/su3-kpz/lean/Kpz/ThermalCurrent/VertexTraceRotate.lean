import Kpz.ThermalCurrent.VertexCovariance

/-!
# The adjoint representation survives taking differences

The mixed difference and the output projection commute with
infinitesimal rotations. A gap on the adjoint component therefore
applies to the full diagonal term in the difference recurrence.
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

variable {Q : Fin N → Obs d n}

theorem trace_generator [NeZero d] (i : Fin n) (Q : One d) (X : Obs d n) :
    adM (Block.sumSpin Q n) ((siteMU i).ptr X) =
      (siteMU i).ptr (adM (Block.sumSpin Q n) X) := by
  rw [Block.sumSpin,ad_apply,ad_apply,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul,
    Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,MU.ptr_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst j
    rw [MU.ptr_sub, ptr_mul_loc_comm, sub_self]
    exact sub_eq_zero.mpr (comm_loc_iff i ((siteMU i).comm_ptr X) Q).symm
  rw [MU.ptr_sub,MU.ptr_mul_left _ (comm_loc_of_ne hj Q),MU.ptr_mul_right _ (comm_loc_of_ne hj Q)]

namespace Adjoint

theorem trace [NeZero d] (hq : Adjoint V Q) (S : Finset (Fin n)) :
    Adjoint V (fun a => traceSites S (Q a)) := by
  induction S using Finset.induction_on with
  | empty => simpa only [traceSites_empty] using hq
  | @insert i S hi ih =>
    intro a b
    dsimp only
    rw [traceSites_insert hi,trace_generator,ih a b,MU.ptr_smul,MU.ptr_sum]
    simp only [MU.ptr_smul,traceSites_insert hi]

theorem smul (hq : Adjoint V Q) (z : ℂ) :
    Adjoint V (fun a => z • Q a) := by
  intro a b
  rw [map_smul,hq a b,smul_comm z,Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun a _ => smul_comm _ _ _

theorem sum {ι : Type} (s : Finset ι) (q : ι → Fin N → Obs d n)
    (hh : ∀ i, Adjoint V (q i)) : Adjoint V (fun a => ∑ i ∈ s, q i a) := by
  intro a b
  rw [map_sum]
  simp only [hh _ _ _,Finset.smul_sum]
  rw [Finset.sum_comm]

theorem projected [NeZero d] (hq : Adjoint V Q) (hr : SpinRotation R V)
    (B S U : Finset (Fin n)) (k : ℕ) :
    Adjoint V (fun a => traceSites U (mixed B S (Sparse.power R (Q a) k))) := by
  refine Adjoint.trace ?_ U
  unfold mixed
  exact Adjoint.sum S.powerset (fun T a => (-1:ℂ)^(S.card-T.card) •
    Sparse.power R (Q a) k (B ∪ T)) (fun T => (hq.power hr (B ∪ T) k).smul _)

end Adjoint

end Sparse
end Kpz.ThermalCurrent
