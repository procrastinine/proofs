import Kpz.ThermalCorrected.FieldExceptions
import Kpz.ThermalState.Duhamel

/-!
# The edge susceptibility in a product state

At zero inverse temperature a fixed chemical field still gives a
nonuniform state. If the field commutes with the spin, the response
of the first spin to a uniform spin field is its one-site variance.
-/

noncomputable section
open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Experiment
open Kpz.Yangian.Periodic Kpz.Yangian.Thermodynamic

namespace Kpz.ThermalState

open Kpz.Yangian.Corrected Kpz.ThermalTransport.FiniteRow
variable {d n : ℕ} [NeZero d] {η : Bond d} {S : Cartesian (One d)} {p : One d}

theorem detached_gibbs {H R : Obs d n} (i : Fin n) (hp : pᴴ = p)
    (hH : Hᴴ = H) (he : H = loc i p + R)
    (hc : ∀ X : One d, Commute (loc i X) R) (X : One d) (β : ℝ) :
    gibbs H β (loc i X) = gibbs p β X := by
  have hw : weight H β = loc i (weight p β) * weight R β := by
    have hl : weight (loc i p) β = loc i (weight p β) := weight_hom (locAlg i) p β
    rw [he,← hl,weight,weight,weight,neg_add,smul_add]
    exact Matrix.exp_add_of_commute _ _ (((hc p).neg_left.neg_right.smul_left β).smul_right β)
  have hk (Y : One d) : Commute (loc i Y) (weight R β) :=
    ((hc Y).neg_right.smul_right β).exp_right
  have hR : (siteMU i).Comm (weight R β) := fun a b => by
    rw [siteMU_E]
    exact (hk (eu a b)).symm.eq
  have ht (Y : One d) :
      trace (loc i Y * weight R β) = ((d:ℂ)⁻¹ * trace Y) * trace (weight R β) := by
    rw [← (siteMU i).trace_ptr,(siteMU i).ptr_mul_right hR,ptr_loc_self,smul_mul_assoc,
      Matrix.one_mul,trace_smul,smul_eq_mul]
  rw [gibbs,gibbs,div_eq_div_iff (partition_ne_zero H β hH) (partition_ne_zero p β hp),
    partition,partition,hw,Matrix.mul_assoc,← (hk X).eq,← Matrix.mul_assoc,loc_mul_loc,ht,ht]
  ring

theorem field_first_gibbs (hp : pᴴ = p) (n : ℕ) (X : One d) :
    gibbs ((fieldBond hp).HZ 0 (n+2)) 1 (loc 0 X) = gibbs p 1 X := by
  refine detached_gibbs _ hp ((fieldBond hp).HZ_conjTranspose _ _)
    (R:=∑ j : Fin n, loc j.succ.castSucc p) ?_ ?_ X 1
  · rw [fieldBond_HZ,Fin.sum_univ_succ]
    rfl
  · intro Y
    exact Commute.sum_right _ _ _ fun j _ =>
      loc_comm (by simp [Ne.symm (Fin.succ_ne_zero j.castSucc)]) _ _

theorem product_edge (hp : pᴴ = p) (hs : ∀ i, Commute p (S i))
    (hη : Isotropic η S) :
    edgeResponse (fieldBond hp) 1 (fun n => loc (0:Fin (n+1)) (S 2)) (S 2) =
      (gibbs p 1 (S 2*S 2)).re := by
  have ht : FirstSites (fun n => loc (0:Fin (n+1)) (S 2)) 0 := by
    simpa using (FirstSites.scaled (1:ℂ) (S 2))
  have h₀ : Isotropic (fieldBond hp) S :=
    ⟨hη.herm,hη.vector,fun i => fieldBond_conserves hp (hs i)⟩
  refine tendsto_nhds_unique (edgeResponse_limit (h₀.basis_zero 2 1) ht) ?_
  rw [← tendsto_add_atTop_iff_nat 1]
  refine tendsto_const_nhds.congr fun n => ?_
  rw [edgeProbe,edgeMatrix_value,Matrix.mul_sum,gibbs_sum,sum_eq_single (0:Fin (n+2))]
  · rw [loc_mul_loc,field_first_gibbs]
  · exact fun j _ hj => spin_cross_zero hη.vector (fieldBond_site hp (hs 0) _) (Ne.symm hj)
  · simp

end Kpz.ThermalState
