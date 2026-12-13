module

public import Mbl.Sun.Quadratic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Time averages from finite signed combinations of translates

For a bounded continuous real correlation, positivity of the
finite quadratic forms implies convergence of its time average. This
also transfers a common lower bound on the plateaus of approximating
systems to the plateau of the limit.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun.Average

open MeasureTheory Filter intervalIntegral
open scoped Topology

/-- Average over a time interval starting at zero. -/
def mean (C : ℝ → ℝ) (T : ℝ) : ℝ := (∫ t in (0 : ℝ)..T, C t) / T

variable {C : ℝ → ℝ} {d : ℝ}

lemma shift_mean (hc : Continuous C) (hb : ∀ t, |C t| ≤ 1) (u : ℝ) :
    Tendsto (fun T => mean (fun t => C (t-u)) T - mean C T) atTop (𝓝 0) := by
  have hint (a b : ℝ) := hc.intervalIntegrable a b (μ := volume)
  have hn (a b : ℝ) : ‖∫ t in a..b, C t‖ ≤ 1 * |b-a| :=
    norm_integral_le_of_norm_le_const (fun t _ => by simpa only [Real.norm_eq_abs] using hb t)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := 2 * |u|)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  rw [sub_zero, mean, mean, integral_comp_sub_right, ← sub_div, norm_div,
    Real.norm_eq_abs T, abs_of_pos hT]
  refine div_le_div_of_nonneg_right ?_ hT.le
  rw [← integral_add_adjacent_intervals (hint (0-u) 0) (hint 0 (T-u)), add_sub_assoc,
    integral_interval_sub_left (hint 0 (T-u)) (hint 0 T)]
  refine (norm_add_le _ _).trans ((add_le_add (hn _ _) (hn _ _)).trans_eq ?_)
  rw [show 0-(0-u) = u by ring, show T-u-T = -u by ring, abs_neg]
  ring

lemma Test.continuous (hc : Continuous C) (w : Test) : Continuous (w.signal C) := by
  induction w with
  | nil => exact continuous_const
  | add w a t ih =>
    exact ih.add (continuous_const.mul (hc.comp (continuous_id.sub continuous_const)))

lemma Test.mean_signal (hc : Continuous C) (hb : ∀ t, |C t| ≤ 1) (w : Test) :
    Tendsto (fun T => mean (w.signal C) T - w.mass * mean C T) atTop (𝓝 0) := by
  induction w with
  | nil => simp [mean, signal, mass]
  | add w a t ih =>
    have h := ih.add ((shift_mean hc hb t).const_mul a)
    rw [mul_zero, add_zero] at h
    refine h.congr' (Eventually.of_forall fun T => ?_)
    have ht : Continuous (fun u => a * C (u-t)) :=
      continuous_const.mul (hc.comp (continuous_id.sub continuous_const))
    simp only [mean, signal, mass]
    rw [intervalIntegral.integral_add ((w.continuous hc).intervalIntegrable _ _) (ht.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
    ring

lemma mean_close (hc : Continuous C) {ε T L : ℝ} (hT : 0 < T)
    (h : ∀ t, |C t - L| ≤ ε) : dist (mean C T) L ≤ ε := by
  have hh := norm_integral_le_of_norm_le_const (a := 0) (b := T)
    (f := fun t => C t - L) (C := ε)
    (fun t _ => by simpa only [Real.norm_eq_abs] using h t)
  rw [integral_sub (hc.intervalIntegrable _ _) (intervalIntegrable_const),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, abs_of_pos hT, Real.norm_eq_abs] at hh
  rw [Real.dist_eq, mean, show (∫ t in (0 : ℝ)..T, C t) / T - L =
      ((∫ t in (0 : ℝ)..T, C t) - T * L) / T by field_simp,
    abs_div, abs_of_pos hT, div_le_iff₀ hT]
  exact hh

/-- Quantitative positivity passes to the actual continuous-time average. -/
theorem time_average (hc : Continuous C) (hb : ∀ t, |C t| ≤ 1)
    (hd : Lower C d) (h0 : 0 ≤ d) :
    d ≤ weight C ∧ Tendsto (mean C) atTop (𝓝 (weight C)) := by
  refine ⟨hd.le_weight, Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨w, hw, hg⟩ := almost_constant hd h0
    ((le_abs_self _).trans (hb 0)) (half_pos he)
  have hs := w.mean_signal hc hb
  simp only [hw, one_mul] at hs
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (Metric.tendsto_nhds.mp hs (ε/2) (half_pos he))] with T hT h
  have ha := mean_close (w.continuous hc) hT hg
  rw [dist_zero_right, ← dist_eq_norm, dist_comm] at h
  exact (dist_triangle _ (mean (w.signal C) T) _).trans_lt (by linarith)

end Mbl.Sun.Average
