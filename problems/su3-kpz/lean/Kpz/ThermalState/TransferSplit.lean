import Kpz.ThermalState.Buffer

/-!
# Cancellation of the common part

Transfer two normalized tests and subtract. The common mass cancels
identically. The difference is a contracted difference of two new
tests, plus an exact finite sum of differences with larger support.
Each summand is charged only its own spatial weight.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable {p a s : ℕ} {H R A A' W : Obs d n} {β M : ℝ}

theorem LocalCut.split (U : LocalCut p H R β M) (hA : LeftTest H β M a A)
    (hA' : LeftTest H β M a A') (hs : s ≤ n) :
    U.full A - U.full A' =
      (1-commonMass M) • (U.residual A s - U.residual A' s) +
      ∑ r ∈ Ico s n, LocalCut.cost M r • (U.increment A r - U.increment A' r) := by
  let X (r : ℕ) := U.adjusted A r - U.adjusted A' r
  have he (r : ℕ) : LocalCut.cost M r • (U.increment A r - U.increment A' r) =
      X (r+1) - X r := by
    rw [increment, increment, add_sub_add_right_eq_sub, ← smul_sub,
      smul_inv_smul₀ (U.cost_pos r).ne']
    unfold X
    abel
  have hs' : (1-commonMass M) • (U.residual A s - U.residual A' s) = X s := by
    rw [residual, residual, ← smul_sub, smul_inv_smul₀ U.remaining_pos.ne',
      sub_sub_sub_cancel_right]
  rw [hs', Finset.sum_congr rfl (fun r _ => he r), Finset.sum_Ico_eq_sub _ hs,
    Finset.sum_range_sub, Finset.sum_range_sub, sub_sub_sub_cancel_right,
    add_sub_cancel]
  unfold X
  rw [U.adjusted_full hA, U.adjusted_full hA']

namespace Buffer
variable (B : Buffer M)

/-- One inductive step. The hypothesis is applied on the shorter
right interval, with the cost of the distance already crossed. -/
theorem step (U : LocalCut p H R β M) (hA : LeftTest H β M a A)
    (hA' : LeftTest H β M a A') (hw : After p W) (hs : a+B.s = p) (hn : B.s ≤ n)
    {g : ℕ} {D : ℝ} (hd : 0 ≤ D)
    (ih : ∀ r {X Y : Obs d n}, LeftTest R β M (p+r) X → LeftTest R β M (p+r) Y →
      ‖midpoint R β (X-Y) W‖ * B.q^g ≤ D * B.q^(B.s+r)) :
    ‖midpoint H β (A-A') W‖ * B.q^g ≤ D := by
  have ha : a ≤ p := by omega
  have hq := B.qpos
  have hz : midpoint H β (A-A') W = midpoint R β (U.full A - U.full A') W := by
    rw [midpoint_sub, U.cut.midpoint_transfer A hw, U.cut.midpoint_transfer A' hw, midpoint_sub]
    rfl
  let F (r : ℕ) := LocalCut.cost M r • (U.increment A r - U.increment A' r)
  let P := (1-commonMass M) • (U.residual A B.s - U.residual A' B.s)
  have hlead : ‖midpoint R β P W‖ * B.q^g ≤ D * ((1-commonMass M) * B.q^(2*B.s)) := by
    unfold P
    rw [midpoint_real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos U.remaining_pos,
      mul_assoc, two_mul, mul_left_comm D]
    exact mul_le_mul_of_nonneg_left
      (ih B.s (U.residual_test hA hs B.enough) (U.residual_test hA' hs B.enough))
      U.remaining_pos.le
  have hterm (r : ℕ) : ‖midpoint R β (F r) W‖ * B.q^g ≤
      D * (LocalCut.cost M r * B.q^(B.s+(r+1))) := by
    unfold F
    rw [midpoint_real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (U.cost_pos r),
      mul_assoc, mul_left_comm D]
    exact mul_le_mul_of_nonneg_left
      (ih (r+1) (U.increment_test hA ha r) (U.increment_test hA' ha r)) (U.cost_pos r).le
  have htail : ‖midpoint R β (∑ r ∈ Ico B.s n, F r) W‖ * B.q^g ≤ D * B.total n := by
    rw [midpoint_sum, total, Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity : 0 ≤ B.q^g)).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun r _ => hterm r
  rw [hz, U.split hA hA' hn, midpoint_add]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity : 0 ≤ B.q^g)).trans ?_
  rw [add_mul]
  refine (add_le_add hlead htail).trans ?_
  rw [← mul_add]
  have hpos : 0 ≤ B.total n := Finset.sum_nonneg fun r _ =>
    mul_nonneg (U.cost_pos r).le (pow_nonneg hq.le _)
  exact mul_le_of_le_one_right hd (by linarith [B.contraction n])

end Buffer
end Kpz.ThermalState
