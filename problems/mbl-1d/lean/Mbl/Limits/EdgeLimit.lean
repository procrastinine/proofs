module

public import Mbl.Limits.EdgeCone
public import Mbl.Limits.EdgeFinite
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Thermodynamic limit of the edge correlation

For bounded fields and bonds the left spin has a well-defined limiting
correlation at every real time. Convergence is uniform on each compact
time interval and applies also to the cross correlations with individual
strings. As a result the recurrence bound for finite-time averages survives
the infinite-volume limit.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open Filter MeasureTheory Finset Mbl.Memory Mbl.Memory.Ising Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace Edge

variable {n k j d : ℕ} {h J : ℕ → ℝ} {M : ℝ}

/-- Reversing time changes the sign of the second amplitude. -/
def Motion.reverse (p : Motion h J n) : Motion h J n where
  a j t := p.a j (-t)
  b j t := -p.b j (-t)
  a_zero j hj := by simp [p.a_zero j hj]
  b_zero j hj := by simp [p.b_zero j hj]
  a_stop j hj t := p.a_stop j hj _
  b_stop j hj t := by simp [p.b_stop j hj]
  da j hj t := by
    have hd := (p.da j hj (-t)).comp t (hasDerivAt_id' t).neg
    convert hd using 1
    · rfl
    · ring
  db j hj t := by
    have hd := ((p.db j hj (-t)).comp t (hasDerivAt_id' t).neg).neg
    convert hd using 1
    · rfl
    · ring

lemma Motion.compare_all (p : Motion h J n) (q : Motion h J k) (hb : Bounded h J M)
    (hn : j+d < n) (hk : j+d < k) (t : ℝ) :
    |p.a j t - q.a j t| ≤ cone M d |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact (p.compare q hb hn hk ht).1
  · rw [abs_of_nonpos ht]
    simpa [reverse] using (p.reverse.compare q.reverse hb hn hk (neg_nonneg.mpr ht)).1

/-- Half-line first-string amplitude as a limit of normalized spin traces. -/
def half (h J : ℕ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  limUnder atTop fun n => (motion h J n).a j t

variable (hb : Bounded h J M)
include hb

/-- Pointwise thermodynamic limit at any real time. -/
theorem half_tendsto (j : ℕ) (t : ℝ) :
    Tendsto (fun n => (motion h J n).a j t) atTop (𝓝 (half h J j t)) := by
  have hc : CauchySeq (fun n => (motion h J n).a j t) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨d, hd⟩ := ((cone_zero M |t|).eventually (gt_mem_nhds hε)).exists
    refine ⟨j+d+1, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt ((motion h J m).compare_all (motion h J n) hb hm hn t) hd
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  rw [half, hx.limUnder_eq]
  exact hx

/-- The finite-to-infinite error has the same factorial bound. -/
theorem half_error (hn : j+d < n) (t : ℝ) :
    |half h J j t - (motion h J n).a j t| ≤ cone M d |t| := by
  apply le_of_tendsto ((half_tendsto hb j t).sub_const ((motion h J n).a j t)).abs
  filter_upwards [eventually_gt_atTop (j+d)] with k hk
  exact (motion h J k).compare_all (motion h J n) hb hk hn t

theorem half_uniform (j : ℕ) :
    TendstoLocallyUniformly (fun n => (motion h J n).a j) (half h J j) atTop := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε t
  obtain ⟨d, hd⟩ := ((cone_zero M (|t|+1)).eventually (gt_mem_nhds hε)).exists
  refine ⟨{s : ℝ | |s| < |t|+1}, (continuous_abs.continuousAt.eventually
    (gt_mem_nhds (by linarith : |t| < |t|+1))), ?_⟩
  filter_upwards [eventually_gt_atTop (j+d)] with n hn s hs
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (half_error hb hn s)
  apply lt_of_le_of_lt _ hd
  have hm := hb.nonneg
  have hs' : |s| < |t| + 1 := hs
  unfold cone
  gcongr

lemma continuous_half (j : ℕ) : Continuous (half h J j) :=
  (half_uniform hb j).continuous
    (Frequently.of_forall fun n => (motion h J n).continuous_a j)

/-- Locally uniform convergence of the edge-spin tracial autocorrelations. -/
theorem edge_uniform :
    TendstoLocallyUniformly (fun n => corr (H n h J) (Z n 0)) (half h J 0) atTop := by
  simpa only [edge_corr] using half_uniform hb 0

lemma half_square (m : ℕ) (t : ℝ) : ∑ j ∈ range m, half h J j t ^ 2 ≤ 1 := by
  apply le_of_tendsto (tendsto_finsetSum (range m) (fun j _ =>
    (half_tendsto hb j t).pow 2))
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (motion h J n).a_square hn t

/-- First take the volume limit at a fixed averaging time. -/
theorem avg_tendsto (j : ℕ) (T : ℝ) :
    Tendsto (fun n => avg ((motion h J n).a j) T) atTop (𝓝 (avg (half h J j) T)) := by
  have ht := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := 0) (b := T) (f := half h J j)
    (F := fun n => (motion h J n).a j) (l := atTop) (fun _ => 1)
    (Eventually.of_forall fun n => ((motion h J n).continuous_a j).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun t _ => by
      rw [Real.norm_eq_abs]
      exact (motion h J n).a_bound j t)
    (continuous_const.intervalIntegrable _ _)
    (Eventually.of_forall fun t _ => half_tendsto hb j t)
  exact ht.div_const T

theorem half_residual (j : ℕ) {T : ℝ} (hT : 0 < T) :
    |residual (half h J) h J j T| ≤ (1/2) / T := by
  apply le_of_tendsto (((avg_tendsto hb (j+1) T).const_mul (J j)).sub
    ((avg_tendsto hb j T).const_mul (h j))).abs
  filter_upwards [eventually_gt_atTop j] with n hn
  exact (motion h J n).residual_bound hn hT

end Edge

end Mbl.Limits
