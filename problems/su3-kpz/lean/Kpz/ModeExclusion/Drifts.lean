import Kpz.ModeExclusion.Separation

/-!
# A typical velocity for a countable collection of drifts

A summable weighted sum of Dirac masses is singular. Differentiation
of measures therefore shows that the total weight within distance
1/j of a typical velocity is little-oh of 1/j. This fact lets the
direct projection argument use all positive time lags together.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped Classical

variable {ι : Type*} {w a : ι → ℝ}

def drifts (w a : ι → ℝ) : Measure ℝ :=
  Measure.sum fun i => ENNReal.ofReal (a i) • Measure.dirac (w i)

lemma drifts_apply (ha : ∀ i, 0 ≤ a i) (hs : Summable a)
    {s : Set ℝ} (hm : MeasurableSet s) :
    drifts w a s = ENNReal.ofReal (∑' i, if w i ∈ s then a i else 0) := by
  have h₀ (i : ι) : 0 ≤ if w i ∈ s then a i else 0 := by split <;> simp [ha]
  have h₁ (i : ι) : (if w i ∈ s then a i else 0) ≤ a i := by split <;> simp [ha]
  rw [drifts,Measure.sum_apply _ hm,
    ENNReal.ofReal_tsum_of_nonneg h₀ (Summable.of_nonneg_of_le h₀ h₁ hs)]
  exact tsum_congr fun i => by
    by_cases h : w i ∈ s <;> simp [Measure.dirac_apply,h]

theorem finite_drifts (w : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : Summable a) :
    IsFiniteMeasure (drifts w a) := by
  constructor
  rw [drifts_apply ha hs MeasurableSet.univ]
  exact ENNReal.ofReal_lt_top

theorem singular_drifts [Countable ι] (w a : ι → ℝ) :
    (drifts w a).MutuallySingular volume := by
  refine Measure.MutuallySingular.sum_left.mpr fun i =>
    Measure.MutuallySingular.mk (s:={w i}ᶜ) (t:={w i}) ?_ (measure_singleton _) ?_
  · simp
  · intro x _
    by_cases h : x = w i <;> simp [h]

def near (w a : ι → ℝ) (v : ℝ) (j : ℕ) : ℝ :=
  ∑' i, if |w i-v| ≤ 1/((j:ℝ)+1) then a i else 0

lemma near_nonnegative (ha : ∀ i, 0 ≤ a i) (v : ℝ) (j : ℕ) : 0 ≤ near w a v j :=
  tsum_nonneg fun i => by split <;> simp [ha]

theorem drift_density [Countable ι] (w : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hs : Summable a) :
    ∀ᵐ v : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
      near w a v j ≤ ε * (1/((j:ℝ)+1)) := by
  let _ := finite_drifts w ha hs
  have h := Besicovitch.ae_tendsto_rnDeriv (drifts w a) volume
  have h0 := Measure.rnDeriv_eq_zero_of_mutuallySingular (singular_drifts w a)
    Measure.AbsolutelyContinuous.rfl
  filter_upwards [h,h0] with v hv hz ε hε
  change (drifts w a).rnDeriv volume v = 0 at hz
  rw [hz] at hv
  have hj : Tendsto (fun j : ℕ => (1:ℝ)/(j+1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun _ => Set.mem_Ioi.mpr (by positivity)⟩
  have hv' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hv.comp hj)
  rw [ENNReal.toReal_zero] at hv'
  filter_upwards [hv'.eventually (gt_mem_nhds (by positivity : 0 < ε/2))] with j hj'
  let u := 1/((j:ℝ)+1)
  change ((drifts w a (Metric.closedBall v u)) / volume (Metric.closedBall v u)).toReal < ε/2 at hj'
  have he : (drifts w a (Metric.closedBall v u)).toReal = near w a v j := by
    rw [drifts_apply ha hs Metric.isClosed_closedBall.measurableSet]
    simp only [Metric.mem_closedBall,Real.dist_eq,u]
    exact ENNReal.toReal_ofReal (near_nonnegative ha v j)
  have hu : 0 < u := by unfold u; positivity
  rw [ENNReal.toReal_div,he,Real.volume_closedBall,ENNReal.toReal_ofReal (by positivity),
    div_lt_iff₀ (by positivity)] at hj'
  change near w a v j ≤ ε * u
  linarith

end Kpz.ModeExclusion
