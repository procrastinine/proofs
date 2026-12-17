import Kpz.ThermalCorrected.Affine
import Kpz.ThermalCorrected.OpenRegular

/-!
# The normalized partition function of an open chain

We use the volume with `n` bonds. Subtracting the value of the free
energy at the base point gives a function equal to one at zero.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.ThermalHierarchy Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology

namespace Kpz.Yangian.Thermodynamic

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem shift_partition_entire (H W : Matrix α α ℂ) :
    Differentiable ℂ (fun z : ℂ => partition (H + z • W) 1) := by
  have hh : Differentiable ℂ (fun z : ℂ => H + z • W) :=
    (differentiable_id.smul_const W).const_add H
  have he : Differentiable ℂ (fun z : ℂ => weight (H + z • W) 1) := by
    simp only [weight,one_smul]
    exact (show Differentiable ℂ (NormedSpace.exp (𝔸 := Matrix α α ℂ)) from fun z =>
      (NormedSpace.exp_analytic z).differentiableAt).comp hh.neg
  exact (Matrix.traceLinearMap α ℂ ℂ).toContinuousLinearMap.differentiable.comp he

variable {d : ℕ} [NeZero d] (η θ : Bond d)

def openPartition (n : ℕ) (z : ℂ) :=
  partition (η.HZ 0 (n+1) + z • θ.HZ 0 (n+1)) 1 / partition (η.HZ 0 (n+1)) 1

theorem openPartition_real (n : ℕ) (x : ℝ) :
    openPartition η θ n x = ((openPartition η θ n x).re:ℂ) ∧ 0 < (openPartition η θ n x).re := by
  rw [openPartition, ← affineBond_HZ]
  obtain ⟨he,hp⟩ := ratio_real (η.HZ_conjTranspose 0 (n+1))
    ((affineBond η θ x).HZ_conjTranspose 0 (n+1))
  rw [he, Complex.ofReal_re]
  exact ⟨rfl,hp⟩

theorem openPartition_normalized : Normalized (openPartition η θ) where
  entire := by
    refine ⟨Real.exp (‖η.h‖+‖η.h‖+‖θ.h‖), Real.one_le_exp_iff.mpr (by positivity), ?_⟩
    filter_upwards with n
    refine ⟨(shift_partition_entire _ _).div_const _, ?_⟩
    intro z hz
    refine (partition_ratio_cost (η.HZ_conjTranspose _ _) _).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp, mul_add, mul_add]
    have h₁ := open_norm η n
    have h₂ := (norm_add_le (η.HZ 0 (n+1)) (z • θ.HZ 0 (n+1))).trans
      (add_le_add h₁ (show ‖z • θ.HZ 0 (n+1)‖ ≤ n*‖θ.h‖ from by
        rw [norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (open_norm θ n)))
    linarith only [h₁,h₂]
  origin := by
    filter_upwards with n
    rw [openPartition, zero_smul, add_zero, div_self (partition_ne_zero _ 1 (η.HZ_conjTranspose _ _))]
  real := Eventually.of_forall (openPartition_real η θ)
  slow := by
    intro a ha
    let D := ‖η.h‖+‖η.h‖+‖θ.h‖+1
    have hD : 0 < D := by unfold D; positivity
    refine ⟨min 1 (Real.log a / D), lt_min one_pos (div_pos (Real.log_pos ha) hD), ?_⟩
    filter_upwards with n x hx
    refine (shifted_ratio_cost (η.HZ_conjTranspose _ _) (θ.HZ_conjTranspose _ _)
      (le_min_iff.mp hx).1).trans ?_
    have he : Real.exp (n * Real.log a) = a^n := by
      rw [Real.exp_nat_mul, Real.exp_log (one_pos.trans ha)]
    rw [← he, Real.exp_le_exp]
    calc
      _ ≤ |x| * (n * D) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg x)
        unfold D
        simp only [mul_add,mul_one]
        linarith only [open_norm η n, open_norm θ n, Nat.cast_nonneg (α:=ℝ) n]
      _ = n * (|x| * D) := mul_left_comm ..
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hD).mp (le_min_iff.mp hx).2)
        (Nat.cast_nonneg _)

end Kpz.Yangian.Thermodynamic

