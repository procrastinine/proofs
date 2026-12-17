import Kpz.ThermalRegister.ThermalRate
import Kpz.ThermalTransport.BufferLength

/-!
# Uniform cost of the register steps

Each of the squared register dimensions comes from a separate sum.
One is the loss in the norm of the word, the other is the number of
matrix units used to estimate the register error.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}


open Real Kpz.Experiment Kpz.Singlet Kpz.ThermalTransport

variable [NeZero d] (η : Bond d) (β : ℝ)

def cost (H : ℝ) := (1+stepCost η β) * correctionBound η (β/2)^4 * H

theorem cost_nonneg {H : ℝ} (hH : 0 ≤ H) : 0 ≤ cost η β H := by
  have := stepCost_nonneg η β
  unfold cost
  positivity

variable {η β} {B M c H : ℝ}

theorem step_sum (hH : 0 ≤ H) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1 + stepCost η β)
    (w : α → α → ℝ) (k : ℕ) (h : ∀ a b,
      w a b ≤ H * (B * Fintype.card α)^2 * exp (-c*((k:ℝ)+1)/M)) :
    ((k:ℝ)+1) * (z * ∑ a, ∑ b, correctionBound η (β/2)^4 * w a b) ≤
      cost η β H * B^2 * (Fintype.card α:ℝ)^4 * (k+1) * exp (-c*((k:ℝ)+1)/M) := by
  let T := H * (B * Fintype.card α)^2 * exp (-c*((k:ℝ)+1)/M)
  have ht : 0 ≤ T := by dsimp [T]; positivity
  calc
    _ ≤ ((k:ℝ)+1) * (z * ∑ _a : α, ∑ _b : α, correctionBound η (β/2)^4 * T) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sum_le_sum fun a _ => sum_le_sum fun b _ => ?_) hz) (by positivity)
      exact mul_le_mul_of_nonneg_left (h a b) (by positivity)
    _ ≤ ((k:ℝ)+1) * ((1 + stepCost η β) *
        ∑ _a : α, ∑ _b : α, correctionBound η (β/2)^4 * T) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz'
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cost,T]
      ring

variable [Nonempty α] {R : Gate α d}

theorem Scales.cost_bound (C : Scales (A := A) Sec R B) (he : η.h = toCfg S.h)
    (hr : Rotates R A S.V) (hH : 0 ≤ H) (h : ThermalRate η β c H)
    (L : Blocks C.grading (stepKernel (A := A) η β R Sec) M) (k : ℕ) :
    let t := cost η β H * B^2 * (Fintype.card α:ℝ)^4 *
      (k+1) * exp (-c*((k:ℝ)+1)/M)
    weightedStep η β R k ≤ t ∧ reverseWeight η β R k ≤ t := by
  have hz := stepCost_nonneg η β
  constructor
  · exact step_sum hH hz (le_add_of_nonneg_left zero_le_one) _ k
      (fun a b => (C.rate he hr h L a b k).1)
  · rw [reverseWeight, reverseStep, ← one_mul (∑ _a, ∑ _b, _)]
    exact step_sum hH zero_le_one (le_add_of_nonneg_right hz) _ k
      (fun a b => (C.rate he hr h L a b k).2)

end Kpz.ThermalRegister
