import Kpz.ThermalState.Order

/-!
# A nonvanishing estimate for interval weights

Dividing an interval weight by the Gibbs weight gives a triangular
equation. Its coefficients change only exponentially little when a
distant site is added. For any fixed left multiplier we keep track of
the norms of earlier terms with geometric weights. This makes the
estimate independent of the size of the matrices.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Finset
variable {N k : ℕ} {M p : ℝ} {X : ℕ → Matrix ι ι ℂ}
  {E : ℕ → ℕ → Matrix ι ι ℂ}

/-- The equation obtained by classifying nonempty sets of cuts by their
last member, together with the locality estimates for the change at that cut. -/
structure Recursion (N : ℕ) (X : ℕ → Matrix ι ι ℂ) (E : ℕ → ℕ → Matrix ι ι ℂ)
    (p M : ℝ) : Prop where
  initial : X 0 = 1
  equation : ∀ k, k ≤ N → X k = 1 - p • ∑ j ∈ range k, X j * E j k
  edge : ∀ k, k < N → ‖E k (k+1)‖ ≤ M
  step : ∀ k, k < N → ∀ j, j < k → ‖E j (k+1)-E j k‖ ≤ M * (1/2)^(k-j)
  nonneg : 0 ≤ p
  small : p*M ≤ 1/12

/-- A geometric average of preceding sizes, including the current one. -/
def past (V : Matrix ι ι ℂ) (X : ℕ → Matrix ι ι ℂ) (k : ℕ) :=
  ∑ j ∈ range (k+1), ‖V * X j‖ * (1/2)^(k-j)

theorem past_next (V : Matrix ι ι ℂ) (X : ℕ → Matrix ι ι ℂ) (k : ℕ) :
    past V X (k+1) = past V X k * (1/2) + ‖V*X (k+1)‖ := by
  rw [past, sum_range_succ, Nat.sub_self, pow_zero, mul_one, past, Finset.sum_mul]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  rw [show k+1-j = k-j+1 by omega, pow_succ, mul_assoc]

namespace Recursion
variable (R : Recursion N X E p M) (V : Matrix ι ι ℂ)
include R

theorem difference (hk : k < N) :
    V * X k - V * X (k+1) =
      p • ((∑ j ∈ range k, V * X j * (E j (k+1) - E j k)) + V * X k * E k (k+1)) := by
  have h : X k - X (k+1) =
      p • ((∑ j ∈ range k, X j * (E j (k+1) - E j k)) + X k * E k (k+1)) := by
    calc
      _ = (1 - p • ∑ j ∈ range k, X j * E j k) -
          (1 - p • ∑ j ∈ range (k+1), X j * E j (k+1)) :=
            congrArg₂ (· - ·) (R.equation k hk.le) (R.equation _ hk)
      _ = _ := by
        simp only [sum_range_succ, Matrix.mul_sub, sum_sub_distrib, smul_add, smul_sub]
        abel
  rw [← Matrix.mul_sub, h, Matrix.mul_smul, Matrix.mul_add, Finset.mul_sum]
  simp only [Matrix.mul_assoc]

theorem difference_bound (hk : k < N) :
    ‖V * X k - V * X (k+1)‖ ≤ p*M * past V X k := by
  rw [R.difference V hk, norm_smul, Real.norm_of_nonneg R.nonneg, mul_assoc p M]
  refine mul_le_mul_of_nonneg_left ?_ R.nonneg
  rw [past, sum_range_succ, Nat.sub_self, pow_zero, mul_one, mul_add M, Finset.mul_sum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine norm_sum_le_of_le _ fun j hj => ?_
    exact ((norm_mul_le (V * X j) (E j (k+1) - E j k)).trans (mul_le_mul_of_nonneg_left
      (R.step _ hk j (mem_range.mp hj)) (norm_nonneg _))).trans_eq (by ring)
  · exact ((norm_mul_le (V * X k) (E k (k+1))).trans
      (mul_le_mul_of_nonneg_left (R.edge _ hk) (norm_nonneg _))).trans_eq (mul_comm _ _)

theorem step_growth (hk : k < N) (ha : past V X k ≤ 3 * ‖V * X k‖) :
    3 * ‖V * X k‖ ≤ 4 * ‖V * X (k+1)‖ := by
  have hp : 0 ≤ past V X k := sum_nonneg fun _ _ => by positivity
  have he := (R.difference_bound V hk).trans (mul_le_mul_of_nonneg_right R.small hp)
  have h := norm_sub_norm_le (V * X k) (V * X (k+1))
  linarith

theorem past_bound (hk : k ≤ N) : past V X k ≤ 3 * ‖V * X k‖ := by
  induction k with
  | zero =>
    simp only [past, Nat.zero_add, sum_range_one, Nat.sub_zero, pow_zero, mul_one]
    linarith [norm_nonneg (V * X 0)]
  | succ k ih =>
    have ha := ih (Nat.le_of_succ_le hk)
    rw [past_next]
    linarith [R.step_growth V hk ha]

theorem cancel (hk : k ≤ N) (hz : V * X k = 0) : V = 0 := by
  induction k with
  | zero => rwa [R.initial, Matrix.mul_one] at hz
  | succ k ih =>
    have h := R.step_growth V hk (R.past_bound V (Nat.le_of_succ_le hk))
    rw [hz, norm_zero] at h
    exact ih (Nat.le_of_succ_le hk) (norm_le_zero_iff.mp (by linarith))

theorem isUnit (hk : k ≤ N) : IsUnit (X k) := by
  apply IsArtinianRing.isUnit_iff_isRightRegular.mpr
  intro V W he
  change V * X k = W * X k at he
  exact sub_eq_zero.mp (R.cancel (V-W) hk (by rw [Matrix.sub_mul, he, sub_self]))

end Recursion
end Kpz.ThermalState.Block
