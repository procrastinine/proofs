import Kpz.Hubbard.FreeExchange
import Kpz.Hubbard.PhysicalCharge

/-!
# Current overlaps of the two Hubbard symmetries

At half filling the charge paired with the number current is the
particle-hole transform of the spin Yangian charge with the opposite
interaction. Thus the spin overlap at −U is also the charge overlap
at U, for any finite temperature and field parameters.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian Kpz.Yangian.Corrected
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.Hubbard

open Kpz.ThermalCurrent
variable (U z β : ℝ)

/-- The current through the central cut for the density (n-1)/2. -/
def numberCurrent (U : ℝ) (i : ℕ) :=
  ThermalState.current (energy U 0 (2*i)) (Yangian.left (centralCut i) number)

/-- The particle-hole transform of the spin charge. -/
def numberYangian (U : ℝ) (n : ℕ) :=
  exchangeAll (n+1) * spinYangian (-U) n * (exchangeAll (n+1))ᴴ

theorem charge_boundary (hU : U ≠ 0) (n : ℕ) :
    spinDeriv (energy U 0 n) (numberYangian U n) =
      (2:ℂ) • (loc 0 number - loc (Fin.last n) number) := by
  have he := exchange_energy (-U) n
  rw [neg_neg] at he
  have hd := (exchange_chains 0 0).density (n+1)
  rw [← he,numberYangian,spinDeriv,mul_turned (exchange_unitary _),mul_turned (exchange_unitary _),
    ← Matrix.sub_mul,← Matrix.mul_sub,smul_turned,← spinDeriv,spinYangian_derivative _ (neg_ne_zero.mpr hU),
    ← smul_turned,Matrix.mul_sub,Matrix.sub_mul,← hd,← hd]

theorem spin_current_overlap (hU : U ≠ 0) :
    Tendsto (fun i => gibbs (freeExponent U β (chemical z) (2*i)) 1
      (spinCurrent U i * spinYangian U (2*i))) atTop (𝓝 (spinResponse U z β:ℂ)) := by
  refine (free_overlap U z β hU).congr fun i => ?_
  rw [spinYangian_eq U hU,mul_smul_comm,gibbs_smul]

theorem charge_current_overlap (hU : U ≠ 0) :
    Tendsto (fun i => gibbs (freeExponent U β (magnetic z) (2*i)) 1
      (numberCurrent U i * numberYangian U (2*i))) atTop (𝓝 (spinResponse (-U) z β:ℂ)) := by
  refine (spin_current_overlap (-U) z β (neg_ne_zero.mpr hU)).congr fun i => ?_
  have he := exchange_exponent (-U) z β (2*i)
  have h := exchange_flow (-U) (centralCut i)
  rw [neg_neg] at he h
  rw [numberCurrent,numberYangian,← he,← h,mul_turned (exchange_unitary _),
    gibbs_turned (exchange_unitary _)]
  rfl

theorem charge_susceptibility (hU : U ≠ 0) :
    Tendsto (fun n => 2 * gibbs (freeExponent U β (magnetic z) n) 1
      (loc 0 number * ∑ i : Fin (n+1), loc i number)) atTop (𝓝 (spinResponse (-U) z β:ℂ)) := by
  refine (free_susceptibility (-U) z β (neg_ne_zero.mpr hU)).congr fun n => ?_
  have he := exchange_exponent (-U) z β n
  rw [neg_neg] at he
  have hd := (exchange_chains 0 0).density (n+1)
  rw [← he]
  simp_rw [hd]
  rw [← Finset.sum_mul,← Finset.mul_sum,mul_turned (exchange_unitary _),
    gibbs_turned (exchange_unitary _)]


end Kpz.Hubbard
