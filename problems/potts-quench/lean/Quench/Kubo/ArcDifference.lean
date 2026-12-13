module

public import Quench.Kubo.MassTrace

/-!
# Changing a Hamiltonian on one time interval under the trace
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

/-- The other factors consume a fraction $1-r$ of the trace Hölder exponents.
The cost of the perturbation on the remaining interval is proportional to $r$. -/
theorem trace_arc_diff (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (ha : 0 < A) (hx : massTrace X ≤ A) (hy : massTrace Y ≤ A)
    (h : TraceBound (toEuclideanLin (Y-X)) 0 M) (hr : 0 ≤ r)
    (hd : TraceBound (toEuclideanLin D) (1-r) (F * Real.exp (Real.log A * (1-r)))) :
    ‖trace (D * exp (r • Y)) - trace (D * exp (r • X))‖ ≤ r*M*F*A := by
  let f (t : ℝ) := trace (D * (exp (t • r • Y) * exp ((1-t) • r • X)))
  let f' (t : ℝ) := trace (D * (exp (t • r • Y) * (r • Y-r • X) * exp ((1-t) • r • X)))
  let tr := (traceLinearMap I ℝ ℂ).toContinuousLinearMap
  have hh (t : ℝ) : HasDerivAt f (f' t) t :=
    tr.hasFDerivAt.comp_hasDerivAt t ((split_deriv (r • X) (r • Y) t).const_mul D)
  have he (t : ℝ) (ht : t ∈ Set.Ico 0 1) : ‖f' t‖ ≤ r*M*F*A := by
    have h₀ := zero_factor_smul h r
    rw [smul_sub,abs_of_nonneg hr] at h₀
    have h₁ := heat_factor hY ha hy (mul_nonneg ht.1 hr)
    have h₂ := heat_factor hX ha hx (mul_nonneg (sub_nonneg.mpr ht.2.le) hr)
    have h₃ := matrix_factor_mul hd (matrix_factor_mul (matrix_factor_mul h₁ h₀) h₂)
    rw [show 1-r+(t*r+0+(1-t)*r) = 1 by ring] at h₃
    unfold f'
    rw [smul_smul,smul_smul (1-t)]
    refine (trace_matrix_bound h₃).trans_eq ?_
    calc
      _ = r*M*F*(Real.exp (Real.log A*(1-r))*Real.exp (Real.log A*(t*r))*
          Real.exp (Real.log A*((1-t)*r))) := by ring
      _ = _ := by
        rw [← Real.exp_add,← Real.exp_add,
          show Real.log A*(1-r)+Real.log A*(t*r)+Real.log A*((1-t)*r) = Real.log A by ring,
          Real.exp_log ha]
  have h₀ := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (hh t).hasDerivWithinAt) he 1 (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [f,one_smul,zero_smul,sub_zero,sub_self,exp_zero,mul_one,one_mul] using h₀

theorem trace_bias_diff (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (ha : 0 < A) (hx : massTrace X ≤ A) (hy : massTrace Y ≤ A)
    (h : TraceBound (toEuclideanLin (Y-X)) 0 M) (hd : TraceBound (toEuclideanLin D) 0 F) :
    ‖trace (D * exp Y) - trace (D * exp X)‖ ≤ M*F*A := by
  simpa only [one_smul,one_mul] using
    trace_arc_diff hX hY ha hx hy h zero_le_one (D := D) (F := F) (by simpa using hd)

end Quench.Potts.Kubo
end
