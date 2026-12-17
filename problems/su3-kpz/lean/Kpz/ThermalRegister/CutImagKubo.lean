import Kpz.ThermalRegister.CutImagAverage

/-!
# Kubo pairing for the imaginary-time mean

Moving the evolution across the thermal inner product exchanges the
negative-imaginary-time average with the conventional Kubo integral.
A charge that commutes with the test then gives zero pairing with its
averaged current, including in the tracial state.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable (H A B Q : Matrix α α ℂ) (β : ℝ)

lemma imaginary_swap (t : ℝ) :
    gibbs H β (B * imaginary H (-t) A) = gibbs H β (imaginary H t B * A) := by
  rw [imaginary,imaginary,neg_neg,Matrix.mul_assoc _ _ A,
    Matrix.mul_assoc (weight H (-t)),gibbs_cycle H (weight H (-t)) _ β
      (commute_weight H (-t) (Commute.refl H)).symm]
  simp only [Matrix.mul_assoc]

lemma gibbs_imagAverage :
    gibbs H β (B * imagAverage H β A) = kubo H β B A := by
  let f : Matrix α α ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X => gibbs H β (B * X)
      map_add' := fun X Y => by rw [Matrix.mul_add,gibbs_add]
      map_smul' := fun c X => by rw [Matrix.mul_smul,gibbs_smul]; rfl }
  change f (imagAverage H β A) = _
  rw [imagAverage_map,kubo]
  exact intervalIntegral.integral_congr fun _ _ => imaginary_swap _ _ _ _ _

lemma imaginary_orthogonal (hc : Commute B Q) :
    gibbs H β (B * imagAverage H β (spinDeriv H Q)) = 0 := by
  have hq : spinDeriv B Q = 0 := by rw [spinDeriv,hc.eq,sub_self,smul_zero]
  by_cases hβ : β = 0
  · subst β
    have he := gibbs_spinDeriv_zero H Q (B*H)
    rw [spinDeriv_mul,spinDeriv_swap Q B,hq,neg_zero,Matrix.zero_mul,zero_add,
      spinDeriv_swap Q H,Matrix.mul_neg,gibbs_neg,neg_eq_zero] at he
    rwa [imagAverage_zero]
  have he := kubo_commutator H B Q β
  rw [hq,gibbs_zero_matrix,neg_zero,kubo_by_parts,mul_neg,neg_eq_zero] at he
  exact (gibbs_imagAverage H _ _ β).trans ((mul_eq_zero.mp he).resolve_left
    (Complex.ofReal_ne_zero.mpr hβ))

end Auxiliary
end Kpz.ThermalTransport
