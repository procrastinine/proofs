module

public import Quench.Kubo.FreeWindows

/-!
# A bounded holomorphic family in the gap between the free intervals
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

/-- The central interval is evolved with $Y$. The lengths of the two
free intervals can be varied by a complex displacement. -/
def arcTrace (X Y D : Matrix I I ℂ) (r : ℝ) (z : ℂ) :=
  trace (D * (exp (((r:ℂ)+z) • X) * (exp ((1-2*r) • Y) * exp (((r:ℂ)-z) • X))))

def arcRatio (X Y D : Matrix I I ℂ) (r : ℝ) (z : ℂ) :=
  arcTrace X Y D r z / massTrace X

theorem arc_entire (X Y D : Matrix I I ℂ) (r : ℝ) :
    Differentiable ℂ (arcRatio X Y D r) := by
  have hd : Differentiable ℂ (fun z : ℂ => exp (z • X)) := by
    simpa only [zero_add] using exp_line_diff 0 X
  exact ((traceLinearMap I ℂ ℂ).toContinuousLinearMap.differentiable.comp
    ((differentiable_const D).mul ((hd.comp (differentiable_const _ |>.add differentiable_id)).mul
      ((differentiable_const (exp ((1-2*r) • Y))).mul (hd.comp
        (differentiable_const _ |>.sub differentiable_id)))))).div_const _

theorem arc_real (X Y D : Matrix I I ℂ) (r u : ℝ) :
    arcTrace X Y D r u =
      trace (D * (exp ((r+u) • X) * (exp ((1-2*r) • Y) * exp ((r-u) • X)))) := by
  rw [arcTrace,RCLike.real_smul_eq_coe_smul (K := ℂ) (r+u),
    RCLike.real_smul_eq_coe_smul (K := ℂ) (r-u),← Complex.ofReal_add,← Complex.ofReal_sub]
  rfl

theorem arc_bound (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (ha : 0 < A) (hx : massTrace X ≤ A) (hy : massTrace Y ≤ A)
    (hd : TraceBound (toEuclideanLin D) 0 F) (hr : 2*r ≤ 1) (hz : |z.re| ≤ r) :
    ‖arcTrace X Y D r z‖ ≤ F*A := by
  have h₁ := trace_gibbs_factor hX ha hx (z := (r:ℂ)+z)
    (by simp;linarith [(abs_le.mp hz).1])
  have h₂ := trace_gibbs_factor hX ha hx (z := (r:ℂ)-z)
    (by simp;linarith [(abs_le.mp hz).2])
  have h₃ := heat_factor hY ha hy (sub_nonneg.mpr hr)
  have h₄ := matrix_factor_mul hd (matrix_factor_mul h₁ (matrix_factor_mul h₃ h₂))
  rw [zero_add,← Real.exp_add,← Real.exp_add,← mul_add,← mul_add,Complex.add_re,
    Complex.sub_re,Complex.ofReal_re,show r+z.re+(1-2*r+(r-z.re)) = 1 by ring,mul_one,
    Real.exp_log ha] at h₄
  exact trace_matrix_bound h₄

variable [Nonempty I]

theorem arcRatio_bound (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (h : TraceBound (toEuclideanLin (Y-X)) 0 M)
    (hd : TraceBound (toEuclideanLin D) 0 F) (hr : 2*r ≤ 1) (hz : |z.re| ≤ r) :
    ‖arcRatio X Y D r z‖ ≤ F*Real.exp M := by
  have ha := massTrace_pos hX
  have hx := partition_growth hX (hY.sub hX) h
  rw [add_sub_cancel] at hx
  have hy : massTrace X ≤ Real.exp M * massTrace X :=
    le_mul_of_one_le_left ha.le (Real.one_le_exp_iff.mpr h.nonnegative)
  rw [arcRatio,norm_div,Complex.norm_real,Real.norm_of_nonneg ha.le,div_le_iff₀ ha,mul_assoc]
  exact arc_bound hX hY (by positivity) hy hx hd hr hz

end Quench.Potts.Kubo
end
