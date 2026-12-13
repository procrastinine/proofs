module

public import Mbl.Limits.Window

/-!
# Escaping point mass

The upper and lower limits of the probabilities of punctured balls
recover the amounts missing from the lower and upper point masses.
Taking the supremum over all indices gives exactly the same answer
as taking the upper limit. This last identity uses continuity from
above for each of the finitely many exceptional indices.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology ENNReal

lemma sub_bounds {p u : ℕ → ℝ} {a b : ℝ}
    (hp : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1)
    (h : ∀ᶠ n in atTop, a - p n ≤ u n ∧ u n ≤ b - p n) :
    (a - liminf p atTop ≤ limsup u atTop ∧ limsup u atTop ≤ b - liminf p atTop) ∧
    (a - limsup p atTop ≤ liminf u atTop ∧ liminf u atTop ≤ b - limsup p atTop) := by
  have hp₁ := isBoundedUnder_of_eventually_ge (f := atTop)
    (Eventually.of_forall fun n => (hp n).1)
  have hp₂ := isBoundedUnder_of_eventually_le (f := atTop)
    (Eventually.of_forall fun n => (hp n).2)
  have hu₁ := isBoundedUnder_of_eventually_ge (f := atTop)
    (Eventually.of_forall fun n => (hu n).1)
  have hu₂ := isBoundedUnder_of_eventually_le (f := atTop)
    (Eventually.of_forall fun n => (hu n).2)
  have ha : IsBoundedUnder (· ≥ ·) atTop (fun n => a - p n) :=
    isBoundedUnder_of_eventually_ge (a := a - 1) (Eventually.of_forall fun n =>
      sub_le_sub le_rfl (hp n).2)
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun n => b - p n) :=
    isBoundedUnder_of_eventually_le (a := b) (Eventually.of_forall fun n =>
      sub_le_self _ (hp n).1)
  simp only [← limsup_const_sub atTop p _ hp₂.isCoboundedUnder_ge hp₁,
    ← liminf_const_sub atTop p _ hp₂ hp₁.isCoboundedUnder_le]
  exact ⟨⟨limsup_le_limsup (h.mono fun _ hn => hn.1) ha.isCoboundedUnder_le hu₂,
    limsup_le_limsup (h.mono fun _ hn => hn.2) hu₁.isCoboundedUnder_le hb⟩,
    ⟨liminf_le_liminf (h.mono fun _ hn => hn.1) ha hu₂.isCoboundedUnder_ge,
      liminf_le_liminf (h.mono fun _ hn => hn.2) hu₁ hb.isCoboundedUnder_ge⟩⟩

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : ℕ → ProbabilityMeasure X} {ν : ProbabilityMeasure X}

/-- The escaping mass associated with the lower limit of point masses. -/
theorem loss_sup (h : Tendsto μ atTop (𝓝 ν)) (c : X) :
    Tendsto (fun w => limsup (fun n => window c (μ n) w) atTop) (𝓝[>] 0)
      (𝓝 (mass c ν - liminf (fun n => mass c (μ n)) atTop)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [squeeze_window h c (half_pos hε)] with w hw
  have he := (sub_bounds (p := fun n => mass c (μ n)) (u := fun n => window c (μ n) w)
    (fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩)
    (fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩) hw).1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [he.1, he.2, hε]

/-- The escaping mass associated with the upper limit of point masses. -/
theorem loss_inf (h : Tendsto μ atTop (𝓝 ν)) (c : X) :
    Tendsto (fun w => liminf (fun n => window c (μ n) w) atTop) (𝓝[>] 0)
      (𝓝 (mass c ν - limsup (fun n => mass c (μ n)) atTop)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [squeeze_window h c (half_pos hε)] with w hw
  have he := (sub_bounds (p := fun n => mass c (μ n)) (u := fun n => window c (μ n) w)
    (fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩)
    (fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩) hw).2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [he.1, he.2, hε]

omit [OpensMeasurableSpace X] in
lemma window_bounded (c : X) (μ : ℕ → ProbabilityMeasure X) (w : ℝ) :
    BddAbove (Set.range fun n => window c (μ n) w) :=
  ⟨1, Set.forall_mem_range.mpr fun _ => measureReal_le_one⟩

/-- The formula for the upper limit remains exact even with a
supremum over all indices. No individual law needs a punctured gap. -/
theorem loss_uniform (h : Tendsto μ atTop (𝓝 ν)) (c : X) :
    Tendsto (fun w => ⨆ n, window c (μ n) w) (𝓝[>] 0)
      (𝓝 (mass c ν - liminf (fun n => mass c (μ n)) atTop)) := by
  let b := mass c ν - liminf (fun n => mass c (μ n)) atTop
  have hl (w : ℝ) : limsup (fun n => window c (μ n) w) atTop ≤
      ⨆ n, window c (μ n) w :=
    limsup_le_of_le
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ =>
        measureReal_nonneg)).isCoboundedUnder_le
      (Eventually.of_forall fun n => le_ciSup (window_bounded c μ w) n)
  have hp : 0 ≤ b := sub_nonneg.mpr ((liminf_le_limsup
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun _ => measureReal_le_one))
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ => measureReal_nonneg))).trans
      (weak_closed h (isClosed_singleton (x := c))))
  rw [tendsto_order]
  constructor
  · intro y hy
    exact ((tendsto_order.mp (loss_sup h c)).1 y hy).mono fun w hw => hw.trans_le (hl w)
  · intro y hy
    obtain ⟨z, hz, hzy⟩ := exists_between hy
    have hw : ∀ᶠ w in 𝓝[>] (0 : ℝ), 0 < w := self_mem_nhdsWithin
    obtain ⟨δ, hd, he⟩ := (hw.and ((tendsto_order.mp (loss_sup h c)).2 z hz)).exists
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt he
      (isBoundedUnder_of_eventually_le (Eventually.of_forall fun _ => measureReal_le_one)))
    have hf : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ n ∈ Finset.range N, window c (μ n) w < z :=
      (Finset.range N).eventually_all.mpr fun n _ =>
        (tendsto_order.mp (window_zero c (μ n))).2 z (hp.trans_lt hz)
    filter_upwards [hf, Ioo_mem_nhdsGT hd] with w hw hwδ
    refine lt_of_le_of_lt (ciSup_le fun n => ?_) hzy
    by_cases hn : n < N
    · exact (hw n (Finset.mem_range.mpr hn)).le
    · exact (window_mono c (μ n) hwδ.2.le).trans (hN n (le_of_not_gt hn)).le

/-- Convergence of the point masses is exactly uniform exclusion
of probability from shrinking punctured neighborhoods. -/
theorem mass_iff_uniform (h : Tendsto μ atTop (𝓝 ν)) (c : X) :
    Tendsto (fun n => mass c (μ n)) atTop (𝓝 (mass c ν)) ↔
    Tendsto (fun w => ⨆ n, window c (μ n) w) (𝓝[>] 0) (𝓝 0) := by
  have hu := loss_uniform h c
  constructor
  · intro ht
    rwa [ht.liminf_eq, sub_self] at hu
  · intro ht
    have he := sub_eq_zero.mp (tendsto_nhds_unique hu ht)
    exact tendsto_of_le_liminf_of_limsup_le he.le (weak_closed h isClosed_singleton)
      (isBoundedUnder_of_eventually_le (Eventually.of_forall fun _ => measureReal_le_one))
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ => measureReal_nonneg))

end Mbl.Limits
