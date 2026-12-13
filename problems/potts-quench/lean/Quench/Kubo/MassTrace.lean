module

public import Quench.Kubo.MarkFactor

/-!
# Thermodynamic estimates for a bounded Hermitian perturbation
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix NormedSpace Protocol
open scoped Matrix.Norms.Operator Classical

variable {I : Type*} [Fintype I] [DecidableEq I]
  {X Y D W : Matrix I I ℂ} {A B M F r s : ℝ} {z w : ℂ}

local notation "V" => EuclideanSpace ℂ I

variable [Nonempty I]

def massTrace (X : Matrix I I ℂ) := (trace (exp X)).re

theorem massTrace_pos (hX : X.IsHermitian) : 0 < massTrace X := by
  obtain ⟨e,d,_,h⟩ := exponential_spectrum hX
  rw [massTrace,h,Complex.ofReal_re]
  let e' : I ≃ EigenIndex V := Fintype.equivFinOfCardEq (by simp)
  let : Nonempty (EigenIndex V) := ⟨e' (Classical.arbitrary I)⟩
  exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

omit [Nonempty I] in
theorem massTrace_eq (hX : X.IsHermitian) : trace (exp X) = ↑(massTrace X) := by
  obtain ⟨e,d,_,h⟩ := exponential_spectrum hX
  rw [massTrace,h,Complex.ofReal_re]

omit [Nonempty I] in
theorem heat_factor (hX : X.IsHermitian) (ha : 0 < A) (hh : massTrace X ≤ A)
    (hr : 0 ≤ r) :
    TraceBound (toEuclideanLin (exp (r • X))) r (Real.exp (Real.log A * r)) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  exact trace_gibbs_factor hX ha hh (z := r) hr

theorem mark_partition (hX : X.IsHermitian) (hd : TraceBound (toEuclideanLin D) 0 F) :
    ‖trace (D * exp X)‖ ≤ F * massTrace X := by
  have ha := massTrace_pos hX
  have he := matrix_factor_mul hd (heat_factor hX ha le_rfl zero_le_one)
  rw [one_smul,zero_add,mul_one,Real.exp_log ha] at he
  exact trace_matrix_bound he

theorem partition_growth (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (h : TraceBound (toEuclideanLin Y) 0 M) :
    massTrace (X+Y) ≤ Real.exp M * massTrace X := by
  let p (t : ℝ) := Real.exp (-(M*t)) * massTrace (X+t • Y)
  let p' (t : ℝ) := Real.exp (-(M*t)) * (-M) * massTrace (X+t • Y) +
    Real.exp (-(M*t)) * (trace (Y * exp (X+t • Y))).re
  have hh (t : ℝ) : HasDerivAt p (p' t) t := by
    have h₀ := (((hasDerivAt_id' t).const_mul M).neg).exp
    rw [mul_one] at h₀
    exact h₀.fun_mul (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (trace_exp_deriv_at X Y t))
  have hc : Continuous p := continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope p p' zero_lt_one hc.continuousOn
    (fun x _ => hh x)
  have h₀ := (Complex.re_le_norm _).trans (mark_partition (hX.add
    (hY.smul (show IsSelfAdjoint t by rfl))) h)
  have h₁ : p' t ≤ 0 := by
    unfold p'
    linarith only [mul_le_mul_of_nonneg_left h₀ (Real.exp_pos (-(M*t))).le]
  rw [he] at h₁
  unfold p at h₁
  rw [mul_one,one_smul,mul_zero,neg_zero,Real.exp_zero,one_mul,zero_smul,add_zero,
    sub_zero,div_one,sub_nonpos,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at h₁
  exact h₁

theorem partition_floor (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (h : TraceBound (toEuclideanLin Y) 0 M) :
    Real.exp (-M) * massTrace X ≤ massTrace (X+Y) := by
  have he := partition_growth (hX.add hY) hY.neg (zero_factor_neg h)
  rw [add_neg_cancel_right] at he
  rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  exact he

end Quench.Potts.Kubo
end
