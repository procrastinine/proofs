import Kpz.ThermalVertex.Trace
import Kpz.ThermalCurrent.VertexLast

/-!
# Dual formula for one difference with a register weight

When the physical site is fresh, the register trace of a difference is
a sum of register traces with new weights. Each new weight has a single
commutator, even when the starting weight is a density matrix.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

/-- Two physical matrix entries label a term of a local conjugation. -/
abbrev Index (d : ℕ) := (Fin d × Fin d) × (Fin d × Fin d)

def physical (i : Fin n) (p : Index d) : Obs d n :=
  loc i (eu p.1.1 p.1.2) * loc i (eu p.2.1 p.2.2)

def weight (R : Gate α d) (p : Index d) (H : Mat α) : Mat α :=
  adM (entry p.2.1 p.2.2 (R.R - 1)) (H * entry p.1.1 p.1.2 R.Rᴴ)

def Fresh (i : Fin n) (M : Joint α d n) : Prop :=
  ∀ U : One d, Commute M (siteHom α _ (loc i U))

lemma fresh_pass (R : Gate α d) (Z : Mat α) (hi : i ∉ E) :
    Fresh i (pass R E (auxHom α _ Z)) := by
  induction E using Finset.induction_on_min with
  | empty =>
    rw [pass_empty]
    exact fun _ => aux_site_comm _ _
  | insert j E hj ih =>
    rw [pass_next R hj]
    rw [mem_insert,not_or] at hi
    intro U
    have h := R.commute_siteHom_Rg (loc_comm_eu hi.1 U)
    exact (h.2.symm.mul_left (ih hi.2 U)).mul_left h.1.symm

lemma moment_term (X Z H : Mat α) (U Y : One d) (hm : Fresh i M) :
    vertexMoment (auxHom α _ X * siteHom α _ (loc i U) *
      adM (auxHom α _ Z * siteHom α _ (loc i Y)) M) H =
      (loc i U * loc i Y) * vertexMoment M (adM (H * X) Z) := by
  rw [vertexMoment_apply,← Matrix.mul_assoc,← Matrix.mul_assoc,← map_mul,
    aux_site_comm,Matrix.mul_assoc,ptrA_siteHom_mul,← vertexMoment_apply,
    vertexMoment_inner (hm _),Matrix.mul_assoc]

theorem delta (R : Gate α d) (H : Mat α) (hm : Fresh i M) :
    vertexMoment (vertexDelta R i M) H =
      ∑ p : Index d, physical i p * vertexMoment M (weight R p H) := by
  have hd : vertexDelta R i M = -((R.Rg i)ᴴ * adM (thA i (R.R-1)) M) := by
    rw [map_sub,map_one,ad_apply,Matrix.sub_mul,Matrix.mul_sub M,Matrix.one_mul,Matrix.mul_one,
      sub_sub_sub_cancel_right,vertexDelta_apply]
    change _ = -((R.Rg i)ᴴ * (R.Rg i * M - M * R.Rg i))
    rw [Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,(R.Rg_unitary _).1,Matrix.one_mul,neg_sub]
  rw [hd,Gate.Rg,← thA_conjTranspose,place_entries,place_entries,vertexMoment_apply,
    Matrix.mul_neg,← ptrAL_apply,map_neg]
  have had {ι : Type} [Fintype ι] (f : ι → Joint α d n) :
      adM (∑ a, f a) M = ∑ a, adM (f a) M := by
    simp only [ad_apply,Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [had,Finset.sum_mul,Finset.mul_sum,map_sum,← Finset.sum_neg_distrib,
    Fintype.sum_prod_type (f := fun p : Index d => physical i p * vertexMoment M (weight R p H))]
  refine sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum,map_sum,← Finset.sum_neg_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [ptrAL_apply,← vertexMoment_apply,moment_term _ _ _ _ _ hm,physical,weight,
    show adM (entry q.1 q.2 (R.R-1)) (H * entry p.1 p.2 R.Rᴴ) =
      -adM (H * entry p.1 p.2 R.Rᴴ) (entry q.1 q.2 (R.R-1)) by rw [ad_apply,ad_apply,neg_sub],
    map_neg,Matrix.mul_neg]

lemma physical_norm [NeZero d] (i : Fin n) (p : Index d) : ‖physical i p‖ ≤ 1 := by
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_mul ?_ ?_ (norm_nonneg _) (zero_le_one : (0:ℝ) ≤ 1)).trans_eq (one_mul (1:ℝ))
  · exact (Kpz.Experiment.norm_loc_op_le _ _).trans (norm_eu_le _ _)
  · exact (Kpz.Experiment.norm_loc_op_le _ _).trans (norm_eu_le _ _)

end Kpz.ThermalRegister.Response

