import Kpz.ThermalCorrected.GibbsProbe
import Kpz.YangianCorrected.WindowTrain

/-!
# Error in transporting spin through a finite row

The commutator error of the transported spin is at most twice the
train error times the norm of the outgoing charge. Both charges may
already be plane waves. An additional primitive at the output allows
the current to be replaced by its imaginary-time average.
-/

noncomputable section

open Matrix MeasureTheory Filter Set Kpz.ThermalCurrent Kpz.ThermalState Kpz.Singlet Kpz.Lax
open scoped Topology InnerProductSpace ComplexConjugate

namespace Kpz.ThermalTransport

open timeSum

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {H K : Matrix ι ι ℂ} {β L : ℝ}

open scoped Matrix.Norms.L2Operator
open Kpz.Yangian.Corrected.Window

namespace FiniteRow

abbrev M (ι : Type) := Matrix ι ι ℂ

variable (U : unitary (M ι)) (A B J Y : M ι)

def carried := A - conjugate U⁻¹ B

theorem change_energy (H K : M ι) :
    ‖H - conjugate U⁻¹ K‖ = ‖(U:M ι)*H-K*U‖ := by
  rw [← CStarRing.norm_coe_unitary_mul U (H - conjugate U⁻¹ K),mul_sub,conjugate,
    inv_inv,← mul_assoc,← mul_assoc]
  change ‖_ - (((U * U⁻¹ : unitary (M ι)) : M ι) * K) * U‖ = _
  rw [mul_inv_cancel,Submonoid.coe_one,one_mul]

theorem change_derivative (H K : M ι) :
    spinDeriv H (conjugate U⁻¹ B) - conjugate U⁻¹ (spinDeriv K B) =
      spinDeriv (H - conjugate U⁻¹ K) (conjugate U⁻¹ B) := by
  have hm (X Y : M ι) :
      conjugate U⁻¹ X * conjugate U⁻¹ Y = conjugate U⁻¹ (X*Y) := by
    rw [conjugate,conjugate,conjugate,inv_inv,mul_assoc,mul_assoc,mul_assoc,
      ← mul_assoc (U:M ι)]
    change _ * (_ * (((U*U⁻¹:unitary (M ι)):M ι) * (Y*U))) = _
    rw [mul_inv_cancel,Submonoid.coe_one,one_mul]
    simp only [mul_assoc]
  rw [spinDeriv,spinDeriv,spinDeriv,sub_mul,mul_sub,hm,hm]
  simp only [conjugate,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,smul_sub]
  abel

theorem error (H K : M ι) (ha : spinDeriv H A = -J) (hb : spinDeriv K B = -Y) :
    ‖spinDeriv H (carried U A B) - (conjugate U⁻¹ Y - J)‖ ≤
      2*‖(U:M ι)*H-K*U‖*‖B‖ := by
  have hs : spinDeriv H (carried U A B) = spinDeriv H A - spinDeriv H (conjugate U⁻¹ B) := by
    simp only [carried,spinDeriv,mul_sub,sub_mul,smul_sub]
    abel
  have he : spinDeriv H (carried U A B) - (conjugate U⁻¹ Y - J) =
      -(spinDeriv H (conjugate U⁻¹ B) - conjugate U⁻¹ (spinDeriv K B)) := by
    rw [hs,ha,hb]
    simp only [conjugate,mul_neg,neg_mul]
    abel
  rw [he,norm_neg,change_derivative,spinDeriv,norm_smul,Complex.norm_I,one_mul]
  exact (norm_comm_le _ _).trans_eq (by rw [change_energy,norm_conjugate])

theorem telescope (V : unitary (M ι)) (C : M ι) :
    carried (U*V) A C = carried V A B + conjugate V⁻¹ (carried U B C) := by
  rw [carried,carried,carried,_root_.mul_inv_rev,conjugate_comp]
  simp only [conjugate,mul_sub,sub_mul]
  abel

omit [DecidableEq ι] in
theorem primitive (K : M ι) (hb : spinDeriv K B = -J) :
    spinDeriv K (B-Y) = -(J + spinDeriv K Y) := by
  rw [← neg_inj] at hb
  unfold spinDeriv at *
  simp only [mul_sub,sub_mul,smul_sub] at *
  linear_combination (norm := abel) -hb

end FiniteRow
end Kpz.ThermalTransport
