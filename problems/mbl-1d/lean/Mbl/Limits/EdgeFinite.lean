module

public import Mbl.Limits.EdgeEnergy
public import Mbl.Memory.Plateau

/-!
# No edge memory in finite chains

A time integral of the equation for the second string at site `j`
ties the Cesàro means of the first strings at `j` and `j+1`. In a
finite chain the mean to the right of the last site is identically
zero. With nonzero transverse fields one can propagate this conclusion
back through every bond, even if some bonds have zero strength.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open Filter MeasureTheory Finset Mbl.Memory Mbl.Memory.Ising Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace Edge

/-- Time average of a real signal. -/
def avg (f : ℝ → ℝ) (T : ℝ) : ℝ := (∫ t in (0 : ℝ)..T, f t) / T

/-- The residual in the recurrence for the time-averaged amplitudes. -/
def residual (a : ℕ → ℝ → ℝ) (h J : ℕ → ℝ) (j : ℕ) (T : ℝ) : ℝ :=
  J j * avg (a (j+1)) T - h j * avg (a j) T

variable {n j : ℕ} {h J : ℕ → ℝ} {T : ℝ}

lemma residual_zero {a : ℕ → ℝ → ℝ}
    (hr : ∀ T, 0 < T → |residual a h J j T| ≤ (1/2) / T) :
    Tendsto (residual a h J j) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ ((tendsto_const_nhds (x := (1/2 : ℝ))).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simpa [Real.norm_eq_abs] using hr t ht

namespace Motion

variable (p : Motion h J n)

/-- The residual is the endpoint term in the integrated equation. -/
theorem residual_eq (hj : j < n) (T : ℝ) :
    residual p.a h J j T = (p.b j T / 2) / T := by
  have h1 : Continuous (fun t => J j * p.a (j+1) t) :=
    continuous_const.mul (p.continuous_a (j+1))
  have h2 : Continuous (fun t => h j * p.a j t) :=
    continuous_const.mul (p.continuous_a j)
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := T) (f' := fun t => 2 * (J j * p.a (j+1) t - h j * p.a j t))
    (fun t _ => p.db j hj t)
    ((continuous_const.mul (h1.sub h2)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    p.b_zero j hj, sub_zero] at hd
  rw [residual, avg, avg, ← hd]
  ring

theorem residual_bound (hj : j < n) (hT : 0 < T) :
    |residual p.a h J j T| ≤ (1/2) / T := by
  rw [p.residual_eq hj, abs_div, abs_div, abs_of_pos hT, abs_of_pos (by norm_num : (0:ℝ)<2)]
  gcongr
  exact p.b_bound _ _

/-- Every first string has zero asymptotic mean in a finite open chain. -/
theorem finite_zero (hh : ∀ i < n, h i ≠ 0) (hj : j ≤ n) :
    Tendsto (avg (p.a j)) atTop (𝓝 0) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction d generalizing j with
  | zero =>
    have he : p.a j = fun _ => 0 := funext (p.a_stop j (by omega))
    rw [show avg (p.a j) = fun _ => 0 by funext t; simp [he, avg]]
    exact tendsto_const_nhds
  | succ d ih =>
    have hj : j < n := by omega
    have ht := ((ih (j := j+1) (by omega)).const_mul (J j)).sub
      (residual_zero (j := j) (h := h) (J := J) (a := p.a)
        fun _ => p.residual_bound hj)
    have he : avg (p.a j) = fun t =>
        (J j * avg (p.a (j+1)) t - residual p.a h J j t) / h j := by
      funext t
      rw [residual, sub_sub_cancel, mul_div_cancel_left₀ _ (hh j hj)]
    rw [he]
    simpa using ht.div_const (h j)

end Motion

/-- With nonzero fields the edge autocorrelation has zero plateau on
every finite interval, without simplicity or nonzero bonds. -/
theorem finite_plateau (h J : ℕ → ℝ) (n : ℕ) (hh : ∀ i < n, h i ≠ 0) :
    plateau (H_hermitian n h J) (Z n 0) = 0 := by
  have ht := (motion h J n).finite_zero hh (Nat.zero_le _)
  rw [edge_corr] at ht
  exact tendsto_nhds_unique (meanCorr_tendsto_plateau (H_hermitian _ _ _)
    (Z_hermitian _ _)) ht

end Edge

end Mbl.Limits
