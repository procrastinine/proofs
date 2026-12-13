module

public import Quench.Kubo.Duhamel
public import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Trace derivative of a matrix exponential in any direction
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix NormedSpace
open scoped Matrix.Norms.Operator
open scoped Classical

variable {I K : Type*} [Fintype I] [DecidableEq I] [RCLike K]

theorem trace_exp_deriv (X B : Matrix I I K) :
    HasDerivAt (fun h : ℝ => trace (exp (X + h • B))) (trace (B * exp X)) 0 := by
  let tr := (traceLinearMap I ℝ K).toContinuousLinearMap
  have hc : Continuous fun s : ℝ => exp (s • X) * B * exp ((1-s) • X) :=
    ((exp_continuous.comp (continuous_id.smul continuous_const)).mul continuous_const).mul
      (exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const))
  have he (s : ℝ) : tr (exp (s • X) * B * exp ((1-s) • X)) = trace (B * exp X) := by
    change trace (exp (s • X) * B * exp ((1-s) • X)) = _
    rw [Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,
      ← Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_right s).smul_left (1-s)),
      ← add_smul,sub_add_cancel,one_smul]
  have hh := tr.hasFDerivAt.comp_hasDerivAt 0 (exp_deriv X B)
  erw [← tr.intervalIntegral_comp_comm (hc.intervalIntegrable 0 1)] at hh
  erw [funext he,intervalIntegral.integral_const] at hh
  simp only [sub_zero,one_smul] at hh
  exact hh

theorem trace_exp_deriv_at (X B : Matrix I I K) (t : ℝ) :
    HasDerivAt (fun h : ℝ => trace (exp (X + h • B)))
      (trace (B * exp (X + t • B))) t := by
  have h := HasDerivAt.comp_sub_const t t (by
    rw [sub_self]
    exact trace_exp_deriv (X+t • B) B :
    HasDerivAt (fun h : ℝ => trace (exp (X+t • B+h • B))) _ (t-t))
  simp only [add_assoc,← add_smul,add_sub_cancel] at h
  exact h

end Quench.Potts.Kubo
end
