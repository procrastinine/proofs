import Kpz.ThermalCorrected.SweepResponse
import Kpz.ThermalCurrent.VertexContract

/-!
# Tracing the leading terms of a sweep

In the physical state both terms in the rotation polynomial vanish.
The normalized register trace of the quadratic term is twice the
one-axis variance, with negative sign.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Matrix Complex PowerSeries
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι α : Type} [Fintype α] [DecidableEq α]
    {F : Cartesian.Family ι (Mat α)} {t : Finset ι} {r m l n s p L : ℕ}
open Cartesian Conjugation

open Kpz.Yangian.Corrected.Symmetric.Rotation
open Metric Ring



open Kpz.CurrentBound Kpz.ThermalTransport.Auxiliary
variable {P : Mat α} {Y : Cartesian (Mat α)}

lemma trace_norm [Nonempty α] {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
    (X : PairM β α) : ‖trL X‖ ≤ ‖X‖ := norm_ptrA X

lemma turn_one (Y : Cartesian (Mat α)) (s : ℕ) :
    turn (jointAux α s) (jointQ s Y) 2 =
      spin s 0 ⊗ₖ Y 1 - spin s 1 ⊗ₖ Y 0 := by
  simp only [turn,LinearMap.coe_mk,AddHom.coe_mk,cross,jointAux,jointQ,
    Function.comp_apply,auxHom_apply,siteHom_apply,← mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul]

lemma turn_two (Y : Cartesian (Mat α)) (s : ℕ) :
    turn (jointAux α s) (turn (jointAux α s) (jointQ s Y)) 2 =
      (spin s 0*spin s 2) ⊗ₖ Y 0 - (spin s 0*spin s 0) ⊗ₖ Y 2 -
      ((spin s 1*spin s 1) ⊗ₖ Y 2 - (spin s 1*spin s 2) ⊗ₖ Y 1) := by
  simp only [turn,LinearMap.coe_mk,AddHom.coe_mk,cross,jointAux,jointQ,mul_sub,
    Function.comp_apply,auxHom_apply,siteHom_apply,← mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul]

lemma scaled_turns (Y : Cartesian (Mat α)) (s : ℕ) (z : ℂ) :
    leading (normal s (jointAux α s)) (jointQ s Y) z 2 =
      (2*z) • ((s:ℂ)⁻¹ • (turn (jointAux α s) (jointQ s Y) 2)) -
      (2*z^2) • ((s:ℂ)⁻¹ • ((s:ℂ)⁻¹ •
        (turn (jointAux α s) (turn (jointAux α s) (jointQ s Y)) 2))) := by
  rw [leading,normal,turn_smul,turn_smul,map_smul]
  rfl

lemma contract_leading (h : Invariant (state P) Y) (s : ℕ) (z : ℂ) :
    contract P (leading (normal s (jointAux α s)) (jointQ s Y) z 2) = 0 := by
  simp only [scaled_turns,turn_one,turn_two,map_sub,map_smul,contract_tensor,h.first,
    zero_smul,sub_zero,smul_zero]

def spinScale (s : ℕ) : ℂ :=
  4*((s:ℂ)*(s+2)/12)/(s:ℂ)^2

lemma trL_leading (Y : Cartesian (Mat α)) (s : ℕ) (z : ℂ) :
    trL (leading (normal s (jointAux α s)) (jointQ s Y) z 2) =
      (z^2*spinScale s) • Y 2 := by
  have ht := trace_invariant (Symmetric.vector s)
  simp only [scaled_turns,turn_one,turn_two,trL_sub,trL_smul,trL_kron,← ntrL_apply,
    ht.first,ht.second,register_variance]
  simp only [show (0:Fin 3) ≠ 2 from by decide,show (1:Fin 3) ≠ 2 from by decide,
    ite_false,ite_true,zero_smul,sub_zero,smul_zero,zero_sub,spinScale]
  module

end Kpz.ThermalTransport.FiniteRow.SpinMoment

