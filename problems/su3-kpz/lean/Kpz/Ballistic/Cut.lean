import Kpz.Ballistic.Charge
import Kpz.ThermalTransport.SweepPair
import Kpz.ThermalOrder.Fields

/-!
# The current through a cut in the presence of a register

Since the register is on the left, its charge must be included in
the prefix. Its coupling to the first spin then commutes with the
entire prefix charge.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}
open Kpz.ThermalOrder

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H K U : Matrix ι ι ℂ}

lemma connected_slide (hl : Uᴴ * U = 1) (hr : U * Uᴴ = 1) (hs : SemiconjBy U H K)
    (A B : Matrix ι ι ℂ) :
    connected H 1 (Uᴴ*A*U) (Uᴴ*B*U) = connected K 1 A B := by
  have he : Uᴴ*A*U*(Uᴴ*B*U) = Uᴴ*(A*B)*U := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ,hr,Matrix.one_mul]
  rw [connected,connected,he,slide_gibbs _ _ hl hr hs,slide_gibbs _ _ hl hr hs,
    slide_gibbs _ _ hl hr hs]

lemma connected_deriv (hs : Commute K H) (A B : Matrix ι ι ℂ) :
    connected K 1 (spinDeriv H A) B = -connected K 1 A (spinDeriv H B) := by
  have h := gibbs_spinDeriv K H (A*B) 1 hs
  rw [spinDeriv_mul,gibbs_add] at h
  rw [connected,connected,gibbs_spinDeriv _ _ _ _ hs,gibbs_spinDeriv _ _ _ _ hs,
    zero_mul,mul_zero,sub_zero,sub_zero]
  exact eq_neg_of_add_eq_zero_left h

lemma connected_bound [Nonempty ι] (hh : Kᴴ = K) {A : Matrix ι ι ℂ} (ha : Aᴴ = A)
    (B : Matrix ι ι ℂ) :
    ‖connected K 1 A B‖ ≤ deviation K 1 A * deviation K 1 B := by
  simpa only [covariance,ha] using deviation_cauchy K 1 A B hh
end

omit [Nonempty α] in
lemma cut_physical (hc : η.Conserves q) (j : Fin n) :
    placeAt (η.jcur2 q) n j.val = -spinDeriv (η.HZ 0 (n+1)) (left j.succ q) := by
  have he (i : Fin n) :
      adM (η.bondF 0 (n+1) (i.val:ℤ)) (left j.succ q) =
        if j = i then adM (η.bondF 0 (n+1) (i.val:ℤ)) (loc i.castSucc q) else 0 := by
    simpa only [left,Fin.succ_inj] using (conserved_bond hc i).partialSum j.succ
  have hd : spinDeriv η.h (loc 0 q + loc 1 q) = 0 := by
    rw [spinDeriv,show η.h * (loc 0 q + loc 1 q) = _ from hc,sub_self,smul_zero]
  have hj : η.jcur2 q = -spinDeriv η.h (loc 0 q) := by
    rw [spinDeriv,Matrix.mul_add,Matrix.add_mul,add_sub_add_comm,smul_add] at hd
    exact eq_neg_of_add_eq_zero_right hd
  rw [spinDeriv,HZ_bonds,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [← ad_apply,he,sum_ite_eq,mem_univ,ite_true]
  have hb : j.val+2 ≤ n+1 := by omega
  rw [placeAt,ite_eq_left (by omega),Int.toNat_natCast,hj,spinDeriv,map_neg,map_smul,
    map_sub,padL_mul hb,padL_mul hb,padL_loc hb 0 0 j.castSucc rfl,ad_apply,Bond.bondF,
    dite_eq_left (by omega),sub_zero,Int.toNat_natCast]

omit [Nonempty α] in
lemma cut_current (hc : η.Conserves q) (hx : Commute X (localCharge Q q)) (j : Fin n) :
    siteHom α _ (placeAt (η.jcur2 q) n j.val) =
      -spinDeriv (free η α n + thA (endSite false n) X) (chargeOn Q q (Iio j.succ)) := by
  have hu := charge_comm hx (show endSite false n ∈ Iio j.succ by
    simp only [mem_Iio,endSite,Bool.false_eq_true,↓reduceIte]; exact Nat.succ_pos _)
  rw [cut_physical hc,spinDeriv,spinDeriv,Matrix.add_mul,Matrix.mul_add _ (free η α n),
    hu.eq,add_sub_add_right_eq_sub,chargeOn,Auxiliary.free,Matrix.mul_add,Matrix.add_mul,
    aux_site_comm,add_sub_add_left_eq_sub,map_neg,map_smul,map_sub,map_mul,map_mul]
  rfl

end Kpz.Ballistic
