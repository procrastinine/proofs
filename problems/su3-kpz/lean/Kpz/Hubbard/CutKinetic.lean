import Kpz.Hubbard.SpinPattern
import Kpz.ThermalState.Window
import Kpz.ThermalCorrected.PatternFlux

/-!
# The part of the Hubbard overlap due to hopping

Only the current on the bond crossing the cut contributes. Its
commutator with the partial spin is the sum of both directions of
hopping, divided by four times the interaction strength.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian Kpz.Yangian.Corrected
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.Hubbard

open Complex
variable {n : ℕ}

set_option maxRecDepth 100000 in
lemma spin_hop_table : left weight * cur hh - cur hh * left weight = -kin := by decide +kernel

/-- The hopping contribution to the physical energy on a bond. -/
def kinetic : Obs 4 2 := -base kin

lemma kinetic_commutator (U : ℝ) :
    spinDeriv (loc (0 : Fin 2) (spin 2)) (bondTerm U 2) =
      (-(1/(4*(U:ℂ)))) • kinetic := by
  have h : loc (0 : Fin 2) (spin 2) = (2:ℂ)⁻¹ • base (left weight) := by
    rw [← pairHom_two,pairHom_left]
    exact loc_smul _ _ _
  have h' : bondTerm U 2 = (2:ℂ)⁻¹ • (I/(U:ℂ)) • base (cur hh) := rfl
  rw [h,h',spinDeriv,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm]
  simp only [smul_smul]
  rw [show (2:ℂ)⁻¹ * (2⁻¹ * (I/(U:ℂ))) = 2⁻¹ * (I/(U:ℂ) * 2⁻¹) by ring,
    ← smul_sub,← map_mul,← map_mul,← map_sub,spin_hop_table,map_neg,← kinetic,smul_smul]
  congr 1
  linear_combination (1/(4*(U:ℂ))) * I_mul_I

lemma cut_deriv_pad (i : Fin n) (q : One 4) (X : Obs 4 2) :
    spinDeriv (Yangian.left i.succ q) (padL 4 0 (n+1) i.val 2 X) =
      padL 4 0 (n+1) i.val 2 (spinDeriv (loc 0 q) X) := by
  have hs : Iio i.succ = insert i.castSucc (Iio i.castSucc) := by
    ext j
    rw [mem_Iio,mem_insert,mem_Iio]
    have : i.succ.val = i.val+1 := rfl
    have : i.castSucc.val = i.val := rfl
    omega
  have hc : Commute (Yangian.left i.castSucc q) (padL 4 0 (n+1) i.val 2 X) :=
    Commute.sum_left _ _ _ fun j hj => commute_separate
      ((loc_before j q).weaken (by exact (show j < i.castSucc from mem_Iio.mp hj))) (pad_after X)
  have he : i.val + 2 ≤ n+1 := by omega
  rw [Yangian.left,hs,sum_insert (by simp),← Yangian.left,spinDeriv,spinDeriv,map_smul,map_sub,
    padL_mul he,padL_mul he,padL_loc he 0 0 i.castSucc rfl,Matrix.add_mul,Matrix.mul_add,
    hc.eq,add_sub_add_right_eq_sub]

lemma cut_kinetic (U : ℝ) (i : Fin n) :
    spinDeriv (Yangian.left i.succ (spin 2)) (padL 4 0 (n+1) i.val 2 (bondTerm U 2)) =
      (-(1/(4*(U:ℂ)))) • padL 4 0 (n+1) i.val 2 kinetic := by
  rw [cut_deriv_pad,kinetic_commutator,map_smul]

end Kpz.Hubbard
