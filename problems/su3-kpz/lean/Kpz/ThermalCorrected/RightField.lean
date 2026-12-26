import Kpz.ThermalCorrected.ProductField
import Kpz.ThermalCorrected.FieldOverlap
import Kpz.ThermalCorrected.CurrentOverlap

/-!
# Product states on intervals

Assigning the field to the right site of every bond leaves the first
site free. A single end term then produces the full product state.
Any observable supported away from that site has the same expectation
with or without the end term.
-/

noncomputable section
open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Experiment
open Kpz.Yangian.Periodic Kpz.Yangian.Thermodynamic

namespace Kpz.ThermalState

open Kpz.Yangian.Corrected Kpz.ThermalTransport.FiniteRow
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n i : ℕ} [NeZero d] {η : Bond d} {S : Cartesian (One d)}
  {p q : One d} {H X : Obs d n} {γ : Type} [Fintype γ] [DecidableEq γ]

def rightField (hp : pᴴ = p) : Bond d :=
  Bond.ofHerm (loc 1 p) (by rw [conjTranspose_loc,hp])

theorem rightField_HZ (hp : pᴴ = p) (n : ℕ) :
    (rightField hp).HZ 0 (n+1) = ∑ i : Fin n, loc i.succ p := by
  rw [HZ_bonds]
  refine sum_congr rfl fun i _ => ?_
  rw [Bond.bondF,dite_eq_left (by omega)]
  change padL d 0 (n+1) ((i.val:ℤ)-0).toNat 2 (loc 1 p) = _
  rw [sub_zero,Int.toNat_natCast,padL_loc (r:=2) (L:=n+1) (o:=i.val) (by omega) 0 1 i.succ rfl]

theorem rightField_conserves (hp : pᴴ = p) (h : Commute p q) : (rightField hp).Conserves q := by
  have ht := site_total h (1:Fin 2)
  rw [Fin.sum_univ_two] at ht
  exact ht.eq

theorem rightField_site (hp : pᴴ = p) (hc : Commute p q) (i : Fin (n+1)) :
    Commute ((rightField hp).HZ 0 (n+1)) (loc i q) := by
  rw [rightField_HZ]
  refine Commute.sum_left _ _ _ fun j _ => ?_
  by_cases hj : j.succ = i
  · rw [hj,commute_iff_eq,loc_mul_loc,loc_mul_loc,hc.eq]
  · exact loc_comm hj _ _

theorem rightField_full (hp : (-p)ᴴ = -p) (η : Bond d) (n : ℕ) :
    fieldEnergy η 0 p n = loc (0 : Fin (n+1)) (-p) + (rightField hp).HZ 0 (n+1) := by
  rw [fieldEnergy,zero_smul,zero_sub,rightField_HZ,Fin.sum_univ_succ,neg_add,loc_neg]
  simp only [loc_neg,sum_neg_distrib]

theorem detached_rest (j : Fin n) (hp : pᴴ = p) (hH : Hᴴ = H)
    (hc : ∀ Y : One d, Commute (loc j Y) H) (hX : ∀ Y : One d, Commute (loc j Y) X)
    (β : ℝ) : gibbs (loc j p + H) β X = gibbs H β X := by
  have hw : weight (loc j p + H) β = loc j (weight p β) * weight H β := by
    have hl : weight (loc j p) β = loc j (weight p β) := weight_hom (locAlg j) p β
    rw [← hl,weight,weight,weight,neg_add,smul_add]
    exact Matrix.exp_add_of_commute _ _ (((hc p).neg_left.neg_right.smul_left β).smul_right β)
  have h₁ (Y : One d) : Commute (loc j Y) (weight H β) :=
    ((hc Y).neg_right.smul_right β).exp_right
  have ht (Z : Obs d n) (hZ : ∀ Y : One d, Commute (loc j Y) Z) :
      trace (loc j (weight p β) * Z) =
        ((d:ℂ)⁻¹ * trace (weight p β)) * trace Z := by
    have h : (siteMU j).Comm Z := fun a b => by
      rw [siteMU_E]
      exact (hZ (eu a b)).symm.eq
    rw [← (siteMU j).trace_ptr,(siteMU j).ptr_mul_right h,ptr_loc_self,smul_mul_assoc,
      Matrix.one_mul,trace_smul,smul_eq_mul]
  have hh : (loc j p + H)ᴴ = loc j p + H := by rw [conjTranspose_add,conjTranspose_loc,hp,hH]
  rw [gibbs,gibbs,div_eq_div_iff (partition_ne_zero _ β hh) (partition_ne_zero H β hH),
    partition,partition,hw,Matrix.mul_assoc,ht _ (fun Y => (h₁ Y).mul_right (hX Y)),ht _ h₁]
  ring

lemma local_current (η : Bond d) (q : One d) (hi : i+2 ≤ n) :
    padL d 0 n i 2 (η.jcur2 q) =
      -spinDeriv (loc (⟨i+1,by omega⟩ : Fin n) q) (padL d 0 n i 2 η.h) := by
  rw [Bond.jcur2,map_smul,map_sub,padL_mul hi,padL_mul hi,
    padL_loc hi 0 1 (⟨i+1,by omega⟩ : Fin n) rfl,spinDeriv,← smul_neg,neg_sub]

lemma local_current_zero (η : Bond d) (hi : i+2 ≤ n)
    (hc : Commute H (loc (⟨i+1,by omega⟩ : Fin n) q))
    (hX : Commute (loc (⟨i+1,by omega⟩ : Fin n) q) X) (β : ℝ) :
    gibbs H β (padL d 0 n i 2 (η.jcur2 q) * X) = 0 := by
  have h := gibbs_spinDeriv H _ (padL d 0 n i 2 η.h * X) β hc
  have hx : spinDeriv (loc (⟨i+1,by omega⟩ : Fin n) q) X = 0 := by
    rw [spinDeriv,hX.eq,sub_self,smul_zero]
  rw [spinDeriv_mul,hx,mul_zero,add_zero] at h
  rw [local_current η q hi,neg_mul,gibbs_neg,h,neg_zero]

end Kpz.ThermalState
