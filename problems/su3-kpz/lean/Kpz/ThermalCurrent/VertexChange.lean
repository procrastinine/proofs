import Kpz.ThermalCurrent.VertexTraceDegree

/-!
# Creation and removal at a marked site

The untraced difference is a commutator followed by a unitary.
After the physical trace the same difference is a projected double
commutator. A fresh site and an output trace each give a register
derivative, and therefore each gives a factor of the vertex scale.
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


variable {z c : ℂ} {Z : Fin n → Joint α d n}

/-- A linear gate with the same scale on all auxiliary generators. -/
def Linear (A : Rep G α) (V : Rep G (Fin d)) (z c : ℂ) (Z : Fin n → Joint α d n) :=
  Turn.LinearGate V (fun a => z • A.T a) c Z

lemma Linear.commutator (h : Linear A V z c Z) (i : Fin n) (Y : Joint α d n) :
    adM (Z i) Y = z • ∑ a, adM (gen A d n a * siteHom α _ (loc i (V.T a))) Y := by
  rw [ad_skew,h i,map_add,map_smul,ad_eq_zero (show Y * 1 = 1 * Y by simp),
    smul_zero,add_zero,map_sum,← Finset.sum_neg_distrib,Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul,smul_mul_assoc,map_smul,ad_skew,smul_neg,neg_neg]
  rfl

theorem Linear.fresh (h : Linear A V z c Z) (hf : (SU α i).Comm Y) :
    adM (Z i) Y =
      z • ∑ a, adM (gen A d n a) Y * siteHom α _ (loc i (V.T a)) := by
  rw [h.commutator]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ad_apply,ad_apply,Matrix.sub_mul,Matrix.mul_assoc,
    ← SU_comm_siteHom hf,← Matrix.mul_assoc,Matrix.mul_assoc Y]

theorem Linear.project (h : Linear A V z c Z) (i : Fin n) (Y : Joint α d n) :
    (SU α i).ptr (adM (Z i) Y) =
      z • ∑ a, adM (gen A d n a) ((SU α i).ptr (siteHom α _ (loc i (V.T a)) * Y)) := by
  rw [h.commutator,MU.ptr_smul,MU.ptr_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc : (SU α i).Comm (gen A d n a) := SU_comm_auxHom i _
  rw [ad_apply,ad_apply,MU.ptr_sub,Matrix.mul_assoc,MU.ptr_mul_left _ hc,
    show gen A d n a * siteHom α _ (loc i (V.T a)) =
      siteHom α _ (loc i (V.T a)) * gen A d n a from aux_site_comm _ _,
    ← Matrix.mul_assoc Y,MU.ptr_mul_right _ hc,cycle_site]

variable [NeZero d]

theorem Regular.local_constant (A : Rep G α) (i : Fin n) (q : One d) :
    Regular (gen A d n) 0 ‖q‖ (siteHom α _ (loc i q)) :=
  (Regular.spin A _).mono le_rfl (Kpz.Experiment.norm_loc_op_le _ _)

theorem Linear.create (h : Linear A V z c Z) (hf : (SU α i).Comm Y)
    (hy : Regular (gen A d n) D M Y) :
    Regular (gen A d n) D (‖z‖ * Turn.cost V * D * M) (adM (Z i) Y) := by
  rw [h.fresh hf]
  have ht (a : Fin N) : Regular (gen A d n) D (D*M*‖V.T a‖)
      (adM (gen A d n a) Y * siteHom α _ (loc i (V.T a))) := by
    simpa only [add_zero] using (hy.derivative a).mul (Regular.local_constant A i (V.T a))
  refine ((Regular.sum (s:=univ) hy.radius (fun a _ => ht a)).smul z).mono le_rfl ?_
  rw [← Finset.mul_sum,Turn.cost]
  exact le_of_eq (by ring)

theorem Linear.erase (h : Linear A V z c Z) (i : Fin n)
    (hy : Regular (gen A d n) D M Y) :
    Regular (gen A d n) D (‖z‖ * d * Turn.cost V * D * M) ((SU α i).ptr (adM (Z i) Y)) := by
  rw [h.project]
  have ht (a : Fin N) : Regular (gen A d n) D (D*(d*(‖V.T a‖*M)))
      (adM (gen A d n a) ((SU α i).ptr (siteHom α _ (loc i (V.T a)) * Y))) := by
    simpa only [zero_add] using (((Regular.local_constant A i (V.T a)).mul hy).trace i).derivative a
  refine ((Regular.sum (s:=univ) hy.radius (fun a _ => ht a)).smul z).mono le_rfl ?_
  rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.sum_mul,Turn.cost]
  exact le_of_eq (by ring)

end Sparse
end Kpz.ThermalCurrent
