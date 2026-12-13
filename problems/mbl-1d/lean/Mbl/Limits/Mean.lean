module

public import Mbl.Limits.Dynamics

/-!
# Moving time windows

Averages of a strongly continuous unitary group converge to the
invariant projection in norm along any family of intervals whose
lengths tend to infinity. On a difference x − U(t)x only two end
intervals contribute to the integral, giving the explicit bound
2 |t| ‖x‖ divided by the window length.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

namespace Dynamics

variable (D : Dynamics E)

/-- Average of the orbit over a time interval. -/
def mean (a b : ℝ) (x : E) : E := (b - a)⁻¹ • ∫ t in a..b, D.U t x

lemma mean_add (a b : ℝ) (x y : E) :
    D.mean a b (x + y) = D.mean a b x + D.mean a b y := by
  simp only [mean, map_add, intervalIntegral.integral_add
    ((D.continuous x).intervalIntegrable a b) ((D.continuous y).intervalIntegrable a b), smul_add]

lemma mean_sub (a b : ℝ) (x y : E) :
    D.mean a b (x - y) = D.mean a b x - D.mean a b y := by
  simp only [mean, map_sub, intervalIntegral.integral_sub
    ((D.continuous x).intervalIntegrable a b) ((D.continuous y).intervalIntegrable a b), smul_sub]

lemma mean_scale (a b : ℝ) (c : ℂ) (x : E) :
    D.mean a b (c • x) = c • D.mean a b x := by
  simp only [mean, map_smul, intervalIntegral.integral_smul, smul_comm c]

lemma integral_bound (a b : ℝ) (x : E) :
    ‖∫ t in a..b, D.U t x‖ ≤ ‖x‖ * |b - a| :=
  intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => (D.U t).norm_map x |>.le)

lemma mean_bound {a b : ℝ} (hab : a < b) (x : E) : ‖D.mean a b x‖ ≤ ‖x‖ := by
  have h := sub_pos.mpr hab
  rw [mean, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.mpr h.ne'),
    mul_comm]
  exact D.integral_bound _ _ _

lemma mean_difference {a b : ℝ} (hab : a < b) (s : ℝ) (x : E) :
    ‖D.mean a b (x - D.U s x)‖ ≤ (2 * ‖x‖ * |s|) / (b - a) := by
  let f (t : ℝ) := D.U t x
  have hf (u v : ℝ) : IntervalIntegrable f volume u v := (D.continuous x).intervalIntegrable u v
  have he : (∫ t in a..b, f t) - (∫ t in a..b, D.U t (D.U s x)) =
      (∫ t in a..a+s, f t) - (∫ t in b..b+s, f t) := by
    simp_rw [← D.add]
    rw [intervalIntegral.integral_comp_add_right (fun t => D.U t x) s]
    have hl := intervalIntegral.integral_add_adjacent_intervals (hf a b) (hf b (b+s))
    have hr := intervalIntegral.integral_add_adjacent_intervals (hf a (a+s)) (hf (a+s) (b+s))
    exact sub_eq_sub_iff_add_eq_add.mpr (hl.trans hr.symm)
  have h := sub_pos.mpr hab
  rw [mean_sub, mean, mean, ← smul_sub, he, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos h, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    ((add_le_add (D.integral_bound _ _ _) (D.integral_bound _ _ _)).trans ?_)) (by positivity)
  rw [add_sub_cancel_left, add_sub_cancel_left]
  linarith

variable {ι : Type*} {l : Filter ι} {a b : ι → ℝ}

lemma mean_difference_tendsto (hw : Tendsto (fun i => b i - a i) l atTop) (s : ℝ) (x : E) :
    Tendsto (fun i => D.mean (a i) (b i) (x - D.U s x)) l (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (g := fun i => 2 * ‖x‖ * |s| / (b i - a i))
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ (tendsto_const_nhds.div_atTop hw))
  filter_upwards [hw.eventually (eventually_gt_atTop 0)] with i hi
  exact D.mean_difference (sub_pos.mp hi) s x

lemma mean_span (hw : Tendsto (fun i => b i - a i) l atTop)
    {x : E} (hx : x ∈ D.differences) :
    Tendsto (fun i => D.mean (a i) (b i) x) l (𝓝 0) := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨s, y⟩, rfl⟩ := hz
    exact D.mean_difference_tendsto hw s y
  | zero => simp [mean]; exact tendsto_const_nhds
  | add _ _ _ _ hy hz => simpa only [mean_add, add_zero] using hy.add hz
  | smul c _ _ hy => simpa only [mean_scale, smul_zero] using hy.const_smul c

variable [CompleteSpace E]

/-- Strong convergence for arbitrary moving time windows. -/
theorem mean_ergodic (hw : Tendsto (fun i => b i - a i) l atTop) (x : E) :
    Tendsto (fun i => D.mean (a i) (b i) x) l (𝓝 (D.conserved x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hm : x - D.conserved x ∈ closure (D.differences : Set E) := D.transient x
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hm (ε / 2) (by positivity)
  have ht := Metric.tendsto_nhds.mp (D.mean_span hw hy) (ε / 2) (by positivity)
  filter_upwards [ht, hw.eventually (eventually_gt_atTop 0)] with i hi hp
  have hc : D.mean (a i) (b i) (D.conserved x) = D.conserved x := by
    simp only [mean, D.conserved_fixed, intervalIntegral.integral_const,
      inv_smul_smul₀ (ne_of_gt hp)]
  have hl := D.mean_bound (sub_pos.mp hp) (x - D.conserved x - y)
  rw [mean_sub, mean_sub, hc] at hl
  rw [dist_zero_right] at hi
  rw [dist_eq_norm] at hd ⊢
  exact lt_of_le_of_lt (norm_le_norm_sub_add _ (D.mean (a i) (b i) y)) (by linarith)

end Dynamics

end Mbl.Limits
