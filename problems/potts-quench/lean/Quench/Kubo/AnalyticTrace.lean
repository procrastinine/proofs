module

public import Quench.Kubo.TraceCap
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.Schwarz

/-!
# A holomorphic bound on the expectation with one detector insertion
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix NormedSpace Protocol
open scoped Matrix.Norms.Operator
open scoped Classical

variable {I : Type*} [Fintype I] [DecidableEq I]
  {X Y : Matrix I I ℂ} {A B : ℝ} {z w : ℂ}

local notation "V" => EuclideanSpace ℂ I

variable [Nonempty I] {R : ℝ} {D : Matrix I I ℂ}

open Metric

def traceMoment (X Y : Matrix I I ℂ) (z : ℂ) := trace (exp (X + z • Y))

def traceMark (X Y D : Matrix I I ℂ) (z : ℂ) := trace (D * exp (X + z • Y))

def tiltedReading (X Y D : Matrix I I ℂ) (z : ℂ) := traceMark X Y D z / traceMoment X Y z

omit [Nonempty I] in
theorem exp_line_diff (X Y : Matrix I I ℂ) :
    Differentiable ℂ (fun z : ℂ => exp (X + z • Y)) := by
  intro z
  have h := exp_analytic (𝕂 := ℂ) (X+z • Y)
  exact h.differentiableAt.comp z (by fun_prop :
    DifferentiableAt ℂ (fun z : ℂ => X + z • Y) z)

omit [Nonempty I] in
theorem traceMoment_diff (X Y : Matrix I I ℂ) : Differentiable ℂ (traceMoment X Y) :=
  (traceLinearMap I ℂ ℂ).toContinuousLinearMap.differentiable.comp (exp_line_diff X Y)

omit [Nonempty I] in
theorem traceMark_diff (X Y D : Matrix I I ℂ) : Differentiable ℂ (traceMark X Y D) :=
  (traceLinearMap I ℂ ℂ).toContinuousLinearMap.differentiable.comp
    ((differentiable_const D).mul (exp_line_diff X Y))

omit [Nonempty I] in
theorem traceMoment_deriv (X Y : Matrix I I ℂ) :
    HasDerivAt (traceMoment X Y) (trace (Y*exp X)) 0 := by
  have h := (traceMoment_diff X Y (↑(0:ℝ))).hasDerivAt
  have he := h.comp_ofReal
  have hr (x : ℝ) : traceMoment X Y x = trace (exp (X + x • Y)) := by
    rw [traceMoment,RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  simp only [hr] at he
  rw [he.unique (trace_exp_deriv X Y),Complex.ofReal_zero] at h
  exact h

theorem BoundedTilt.mark (h : BoundedTilt A X Y R) (hd : BoundedTilt A X D R)
    (hR : 0 < R) (ha : 0 < A) (hz : ‖z‖ ≤ R/2) :
    ‖traceMark X Y D z‖ ≤ A/(R/2) := by
  have he := traceMoment_deriv (X+z • Y) D
  rw [traceMark,← he.deriv]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hR)
    (traceMoment_diff _ _).diffContOnCl
  intro w hw
  rw [mem_sphere,dist_zero_right] at hw
  exact h.bidisc hd ha hz hw.le

theorem BoundedTilt.change (h : BoundedTilt A X Y R) (ha : 0 < A) (hz : ‖z‖ < R) :
    ‖traceMoment X Y z - trace (exp X)‖ ≤ (A+‖trace (exp X)‖)/R * ‖z‖ := by
  have h₀ : traceMoment X Y 0 = trace (exp X) := by simp [traceMoment]
  have hh : Set.MapsTo (traceMoment X Y) (ball 0 R)
      (closedBall (traceMoment X Y 0) (A + ‖trace (exp X)‖)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm,h₀]
    refine (norm_sub_le _ _).trans (add_le_add_left (h.disc ha ?_) _)
    rw [mem_ball,dist_zero_right] at hw
    exact hw.le
  have h₁ := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (traceMoment_diff _ _).differentiableOn hh (show z ∈ ball 0 R by simpa using hz)
  rwa [dist_eq_norm,h₀,dist_zero_right] at h₁

end Quench.Potts.Kubo
end
