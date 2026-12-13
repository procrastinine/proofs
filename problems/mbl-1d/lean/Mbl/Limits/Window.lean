module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Punctured windows for a weakly convergent sequence of laws

Near any point of a metric space one can test how much probability
approaches that point while remaining distinct from it. Portmanteau
bounds on open and closed balls give a two-sided estimate uniform in
the radius once it is small, with the required index of the sequence
allowed to depend on the radius.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- Probability at a prescribed point. -/
def mass (c : X) (μ : ProbabilityMeasure X) : ℝ := (μ : Measure X).real {c}

/-- Probability at strictly positive distance less than w from c. -/
def window (c : X) (μ : ProbabilityMeasure X) (w : ℝ) : ℝ :=
  (μ : Measure X).real (Metric.ball c w \ {c})

lemma window_eq (c : X) (μ : ProbabilityMeasure X) {w : ℝ} (hw : 0 < w) :
    window c μ w = (μ : Measure X).real (Metric.ball c w) - mass c μ :=
  measureReal_sdiff (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hw))
    (measurableSet_singleton _)

omit [OpensMeasurableSpace X] in
lemma window_mono (c : X) (μ : ProbabilityMeasure X) : Monotone (window c μ) :=
  fun _ _ h => measureReal_mono (Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball h))

lemma closed_ball_limit (c : X) (μ : ProbabilityMeasure X) :
    Tendsto (fun w : ℝ => (μ : Measure X).real (Metric.closedBall c w))
      (𝓝[>] 0) (𝓝 (mass c μ)) := by
  have he (S : Set X) (hs : MeasurableSet S) : (μ : Measure X).real S =
      ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂(μ : Measure X) := by
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  unfold mass
  simp_rw [fun w => he (Metric.closedBall c w) Metric.isClosed_closedBall.measurableSet,
    he {c} (measurableSet_singleton _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun _ => (measurable_const.indicator
      Metric.isClosed_closedBall.measurableSet).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => ?_)
    (integrable_const _) (Eventually.of_forall fun x => ?_)
  · simp only [Set.indicator]
    split <;> simp
  · refine tendsto_const_nhds.congr' ?_
    by_cases hx : x = c
    · subst x
      filter_upwards [self_mem_nhdsWithin] with w hw
      simp [Metric.mem_closedBall_self (le_of_lt hw)]
    · filter_upwards [Ioo_mem_nhdsGT (dist_pos.mpr hx)] with w hw
      simp [hx, Metric.mem_closedBall, not_le.mpr hw.2]

theorem window_zero (c : X) (μ : ProbabilityMeasure X) :
    Tendsto (window c μ) (𝓝[>] 0) (𝓝 0) := by
  have ht := (closed_ball_limit c μ).sub_const (mass c μ)
  rw [sub_self] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [window_eq _ _ hw]
  exact sub_le_sub (measureReal_mono (μ := (μ : Measure X)) Metric.ball_subset_closedBall) le_rfl

variable {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}

lemma weak_open (h : Tendsto μ atTop (𝓝 ν)) {S : Set X} (hs : IsOpen S) :
    (ν : Measure X).real S ≤ liminf (fun n => (μ n : Measure X).real S) atTop := by
  have he := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hs
  have hb : ∀ᶠ n in atTop, (μ n : Measure X) S ≤ 1 := Eventually.of_forall fun _ => prob_le_one
  simp only [measureReal_def]
  rw [ENNReal.liminf_toReal_eq ENNReal.one_ne_top hb]
  exact ENNReal.toReal_mono
    (ne_of_lt (((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
      (limsup_le_of_le (by isBoundedDefault) hb)).trans_lt
      ENNReal.one_lt_top)) he

lemma weak_closed (h : Tendsto μ atTop (𝓝 ν)) {S : Set X} (hs : IsClosed S) :
    limsup (fun n => (μ n : Measure X).real S) atTop ≤ (ν : Measure X).real S := by
  have he := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hs
  have hb : ∀ᶠ n in atTop, (μ n : Measure X) S ≤ 1 := Eventually.of_forall fun _ => prob_le_one
  simp only [measureReal_def]
  rw [ENNReal.limsup_toReal_eq ENNReal.one_ne_top hb]
  exact ENNReal.toReal_mono (measure_ne_top _ _) he

/-- A direct portmanteau squeeze works at every sufficiently small
radius, without choosing continuity points of the limiting measure. -/
theorem squeeze_window (h : Tendsto μ atTop (𝓝 ν)) (c : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      mass c ν - ε - mass c (μ n) ≤ window c (μ n) w ∧
      window c (μ n) w ≤ mass c ν + ε - mass c (μ n) := by
  have ht := (tendsto_order.mp (closed_ball_limit c ν)).2 (mass c ν + ε)
    (lt_add_of_pos_right _ hε)
  filter_upwards [ht, self_mem_nhdsWithin] with w hw hp
  have hl : mass c ν - ε <
      liminf (fun n => (μ n : Measure X).real (Metric.ball c w)) atTop :=
    (sub_lt_self _ hε).trans_le
      ((measureReal_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hp))).trans
        (weak_open h Metric.isOpen_ball))
  have hu := (weak_closed h (Metric.isClosed_closedBall (x := c) (ε := w))).trans_lt hw
  filter_upwards [eventually_lt_of_lt_liminf hl
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ => measureReal_nonneg)),
    eventually_lt_of_limsup_lt hu
      (isBoundedUnder_of_eventually_le (Eventually.of_forall fun _ => measureReal_le_one))]
    with n h₁ h₂
  rw [window_eq _ _ hp]
  exact ⟨sub_le_sub h₁.le le_rfl, sub_le_sub
    ((measureReal_mono Metric.ball_subset_closedBall).trans h₂.le) le_rfl⟩

end Mbl.Limits
