module

public import Quench.Kubo.ArcDifference

/-!
# Leaving two short unperturbed intervals next to a detector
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

theorem heat_join (X : Matrix I I ℂ) (r s : ℝ) :
    exp (r • X) * exp (s • X) = exp ((r+s) • X) := by
  rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left _).smul_right _),add_smul]

def protectedTrace (X Y D : Matrix I I ℂ) (r : ℝ) :=
  trace (D * (exp (r • X) * (exp ((1-2*r) • Y) * exp (r • X))))

theorem protect_error (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (ha : 0 < A) (hx : massTrace X ≤ A) (hy : massTrace Y ≤ A)
    (h : TraceBound (toEuclideanLin (Y-X)) 0 M) (hr : 0 ≤ r) (hr' : 2*r ≤ 1)
    (hd : TraceBound (toEuclideanLin D) 0 F) :
    ‖trace (D * exp Y) - protectedTrace X Y D r‖ ≤ 2*r*M*F*A := by
  have h₀ := matrix_factor_mul (heat_factor hY ha hy
    (sub_nonneg.mpr (show r ≤ 1 by linarith))) hd
  rw [add_zero,mul_comm _ F] at h₀
  have h₁ := matrix_factor_mul hd (matrix_factor_mul (heat_factor hX ha hx hr)
    (heat_factor hY ha hy (sub_nonneg.mpr hr')))
  rw [zero_add,← Real.exp_add,← mul_add,show r+(1-2*r) = 1-r by ring] at h₁
  have h₂ := trace_arc_diff hX hY ha hx hy h hr h₀
  have h₃ := trace_arc_diff hX hY ha hx hy h hr h₁
  rw [trace_mul_cycle,heat_join,show r+(1-r) = 1 by ring,one_smul,trace_mul_comm,
    trace_mul_cycle (exp ((1-r) • Y)),trace_mul_comm (_ * exp ((1-r) • Y))] at h₂
  simp only [Matrix.mul_assoc,heat_join,show 1-2*r+r = 1-r by ring] at h₃
  rw [protectedTrace]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₂ h₃).trans_eq ?_)
  ring

end Quench.Potts.Kubo
end
