import Kpz.ThermalCurrent.VertexDegree

/-!
# Register derivatives of a projected commutator

A local physical projection annihilates the commutator with a
one-site operator. Applied to the gate, it leaves a commutator
with a register coefficient. This is small on regular inputs even
when they already depend on the site being traced.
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

variable {D M : ℝ}


theorem cycle_site (i : Fin n) (Y : Joint α d n) (q : One d) :
    (SU α i).ptr (Y * siteHom α _ (loc i q)) = (SU α i).ptr (siteHom α _ (loc i q) * Y) := by
  rw [siteHom_loc_eq_sum, Finset.mul_sum, Finset.sum_mul,MU.ptr_sum,MU.ptr_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul,MU.ptr_sum,MU.ptr_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_smul_comm,smul_mul_assoc,MU.ptr_smul,MU.ptr_smul,ptr_mul_E_comm]

theorem ptr_comm (A : Rep G α) (i : Fin n) (Y : Joint α d n) (a : Fin N) :
    (SU α i).ptr (adM (gen A d n a) Y) = adM (gen A d n a) ((SU α i).ptr Y) := by
  have hc := SU_comm_auxHom (d:=d) i ((A.T a))
  rw [ad_apply,ad_apply,gen,MU.ptr_sub,MU.ptr_mul_left _ hc,MU.ptr_mul_right _ hc]

variable [NeZero d]

theorem joint_trace_norm (i : Fin n) (Y : Joint α d n) :
    ‖(SU α i).ptr Y‖ ≤ d * ‖Y‖ := by
  have hs (a b : Fin d) : ‖(SU α i).E a b‖ ≤ 1 := by
    rw [SU_E]
    exact (norm_siteHom _ _).trans ((Kpz.Experiment.norm_loc_op_le _ _).trans (norm_eu_le _ _))
  have ht (a b : Fin d) : ‖(SU α i).E a b * Y * (SU α i).E b a‖ ≤ ‖Y‖ := by
    refine (norm_mul_le ..).trans ((mul_le_mul
      ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (hs a b) (norm_nonneg _)))
      (hs b a) (norm_nonneg _) (by positivity)).trans_eq ?_)
    ring
  rw [MU.ptr,norm_smul,norm_inv,Fintype.card_fin,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun a _ =>
    norm_sum_le_of_le _ fun b _ => ht a b) (by positivity : 0 ≤ (d:ℝ)⁻¹)).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem Regular.trace (h : Regular (gen A d n) D M Y) (i : Fin n) :
    Regular (gen A d n) D (d*M) ((SU α i).ptr Y) :=
  h.lift (L := (SU α i).ptrL) (fun a z => ptr_comm _ _ z a) (joint_trace_norm i)
    (Nat.cast_nonneg _)


end Sparse
end Kpz.ThermalCurrent
