module

public import Mbl.Limits.EdgeLimit

/-!
# Partial edge charges

For a nonzero bond sequence the coefficient recurrence singles out a
formal edge charge. Truncating after finitely many sites leaves a single
endpoint contribution to its derivative. Each partial charge pairs with
the original spin to give exactly one at time zero.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open Filter MeasureTheory Finset Mbl.Memory Mbl.Memory.Ising Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace Edge

/-- The edge profile, with site zero at the free boundary. -/
def r (h J : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => r h J j * h j / J j

/-- Squared norm of the first `m` profile coefficients. -/
def mass (h J : ℕ → ℝ) (m : ℕ) : ℝ := ∑ j ∈ range m, r h J j ^ 2

/-- Overlap with the truncated charge. -/
def charge (h J : ℕ → ℝ) (a : ℕ → ℝ → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range m, r h J j * a j t

variable {n m : ℕ} {h J : ℕ → ℝ} {M : ℝ}

lemma mass_nonneg (h J : ℕ → ℝ) (m : ℕ) : 0 ≤ mass h J m :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma mass_mono (h J : ℕ → ℝ) : Monotone (mass h J) :=
  fun _ _ hs => sum_le_sum_of_subset_of_nonneg (range_mono hs) (fun _ _ _ => sq_nonneg _)

lemma mass_one (h J : ℕ → ℝ) (hm : 0 < m) : 1 ≤ mass h J m := by
  simpa [mass, r] using (mass_mono h J (show 1 ≤ m from hm))

lemma mass_pos (h J : ℕ → ℝ) (hm : 0 < m) : 0 < mass h J m :=
  lt_of_lt_of_le zero_lt_one (mass_one h J hm)

namespace Motion

variable (p : Motion h J n)

/-- The discrepancy of a partial charge is supported at its endpoint. -/
theorem charge_deriv (hJ : ∀ j, J j ≠ 0) (hm : m+1 ≤ n) (t : ℝ) :
    HasDerivAt (charge h J p.a (m+1)) (2 * h m * r h J m * p.b m t) t := by
  induction m with
  | zero =>
    rw [show charge h J p.a (0+1) = p.a 0 by funext s; simp [charge, r]]
    simpa [prev, r, mul_assoc] using p.da 0 (by omega) t
  | succ m ih =>
    have hd := (ih (by omega)).add ((p.da (m+1) (by omega) t).const_mul (r h J (m+1)))
    rw [show charge h J p.a (m+1+1) = fun s =>
      charge h J p.a (m+1) s + r h J (m+1) * p.a (m+1) s by
      funext s; simp [charge, sum_range_succ]]
    convert hd using 1
    rw [show prev J (m+1) = J m by simp [prev], Nat.add_sub_cancel, r]
    field_simp [hJ m]
    ring

lemma charge_initial (hm : m+1 ≤ n) : charge h J p.a (m+1) 0 = 1 := by
  unfold charge
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos m))]
  · rw [p.a_zero 0 (by omega)]
    simp [r]
  · intro i hi hi0
    rw [p.a_zero i (lt_of_lt_of_le (mem_range.mp hi) hm), ite_eq_right hi0, mul_zero]

theorem charge_bound (hJ : ∀ j, J j ≠ 0) (hm : m+1 ≤ n) (t : ℝ) :
    |charge h J p.a (m+1) t - 1| ≤ 2 * |h m| * |r h J m| * |t| := by
  rw [← p.charge_initial hm]
  refine variation (f' := fun s => 2 * h m * r h J m * p.b m s)
    (p.charge_deriv hJ hm) (fun s => ?_) t
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_of_le_one_right (by positivity) (p.b_bound _ _)

end Motion

variable (hb : Bounded h J M)
include hb

theorem charge_bound (hJ : ∀ j, J j ≠ 0) (m : ℕ) (t : ℝ) :
    |charge h J (half h J) (m+1) t - 1| ≤ 2 * |h m| * |r h J m| * |t| := by
  have ht : Tendsto (fun n => charge h J (motion h J n).a (m+1) t) atTop
      (𝓝 (charge h J (half h J) (m+1) t)) :=
    tendsto_finsetSum (range (m+1)) fun j _ => (half_tendsto hb j t).const_mul (r h J j)
  apply le_of_tendsto (ht.sub_const 1).abs
  filter_upwards [eventually_ge_atTop (m+1)] with n hn
  exact (motion h J n).charge_bound hJ hn t

end Edge

end Mbl.Limits
