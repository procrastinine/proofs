import Kpz.ModeExclusion.LagNorm

/-!
# Velocity measures of transported scalar fields

A nonzero absolutely continuous velocity measure suffices. At almost
every velocity for that measure, the overlap of two positive translated
pulses at lag j decays no faster than a constant divided by j.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion


open scoped ENNReal

variable {ν : Measure ℝ} [IsFiniteMeasure ν]

lemma velocity_density (hν : ν ≪ volume) :
    ∀ᵐ v ∂ν, ∃ D ε : ℝ, 0 < D ∧ 0 < ε ∧ ∀ u, 0 < u → u < ε →
      D * u ≤ ν.real (Metric.closedBall v u) := by
  filter_upwards [hν.ae_le (Besicovitch.ae_tendsto_rnDeriv ν volume),
    hν.ae_le (Measure.rnDeriv_lt_top ν volume),Measure.rnDeriv_pos hν] with v hv hf hp
  let D := (ν.rnDeriv volume v).toReal
  have hD : 0 < D := ENNReal.toReal_pos hp.ne' hf.ne
  have h := (ENNReal.tendsto_toReal hf.ne).comp hv
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhdsWithin_iff.mp
    (h.eventually (lt_mem_nhds (show D/2 < D by linarith)))
  refine ⟨D,ε,hD,hε,fun u hu hu' => ?_⟩
  have h' : D/2 < ((ν (Metric.closedBall v u))/(volume (Metric.closedBall v u))).toReal :=
    hb (show u ∈ Metric.ball (0:ℝ) ε ∩ Set.Ioi 0 from
      ⟨by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hu] using hu',hu⟩)
  rw [ENNReal.toReal_div,Real.volume_closedBall,ENNReal.toReal_ofReal (by positivity),
    lt_div_iff₀ (by positivity)] at h'
  rw [Measure.real]
  linarith

/-- Autocorrelation of a free pulse averaged over its velocity measure. -/
def freeLag (ν : Measure ℝ) (g : ℝ → ℝ) (v : ℝ) (j : ℕ) : ℝ :=
  ∫ w, g (((j:ℝ)+1)*(v-w)) ∂ν

lemma free_lower (hν : ν ≪ volume) {g : ℝ → ℝ}
    (hm : Measurable g) (hc : ContinuousAt g 0) (hp : 0 < g 0)
    (hn : ∀ x, 0 ≤ g x) {M : ℝ} (hb : ∀ x, g x ≤ M) :
    ∀ᵐ v ∂ν, ∃ b : ℝ, 0 < b ∧ ∀ j : ℕ, b*(1/((j:ℝ)+1)) ≤ freeLag ν g v j := by
  obtain ⟨δ,hδ,hg⟩ := Metric.mem_nhds_iff.mp
    (hc.eventually (lt_mem_nhds (show g 0/2 < g 0 by linarith)))
  filter_upwards [velocity_density hν] with v hv
  obtain ⟨D,ε,hD,hε,hd⟩ := hv
  let a := min ε δ/2
  have ha : 0 < a := by unfold a; positivity
  have haε : a < ε := by unfold a; linarith [min_le_left ε δ]
  have haδ : a < δ := by unfold a; linarith [min_le_right ε δ]
  refine ⟨D*a*(g 0/2),by positivity,fun j => ?_⟩
  let t := (j:ℝ)+1
  have ht : 1 ≤ t := by simp [t]
  have ht' : 0 < t := by positivity
  let f := fun w : ℝ => g (t*(v-w))
  let s := Metric.closedBall v (a/t)
  have hi : Integrable f ν := Integrable.of_bound
    (hm.comp (show Measurable fun w => t*(v-w) by fun_prop)).aestronglyMeasurable M
    (Eventually.of_forall fun w => by
      rw [Real.norm_of_nonneg (hn _)]
      exact hb _)
  have he (w : ℝ) (hw : w ∈ s) : g 0/2 ≤ f w := by
    rw [show s = Metric.closedBall v (a/t) from rfl,Metric.mem_closedBall,
      Real.dist_eq,abs_sub_comm,le_div_iff₀ ht'] at hw
    exact le_of_lt (hg (show t*(v-w) ∈ Metric.ball (0:ℝ) δ by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos ht',mul_comm]
      exact hw.trans_lt haδ))
  calc
    _ = D*(a/t)*(g 0/2) := by unfold t; ring
    _ ≤ ν.real s*(g 0/2) := mul_le_mul_of_nonneg_right
      (hd _ (by positivity) ((div_le_self ha.le ht).trans_lt haε)) (by positivity)
    _ = ∫ _ in s, g 0/2 ∂ν := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ w in s, f w ∂ν := setIntegral_mono_on (integrable_const _)
        hi.integrableOn Metric.isClosed_closedBall.measurableSet he
    _ ≤ ∫ w, f w ∂ν := setIntegral_le_integral hi (Eventually.of_forall (fun _ => hn _))

theorem free_signal (hν : ν ≪ volume) (h₀ : ν ≠ 0) {g : ℝ → ℝ}
    (hm : Measurable g) (hc : ContinuousAt g 0) (hp : 0 < g 0)
    (hn : ∀ x, 0 ≤ g x) {M : ℝ} (hb : ∀ x, g x ≤ M) :
    ∃ S : Set ℝ, volume S ≠ 0 ∧
      ∀ v ∈ S, ∃ b : ℝ, 0 < b ∧ ∀ j : ℕ, b*(1/((j:ℝ)+1)) ≤ freeLag ν g v j := by
  let _ := ae_neBot.mpr h₀
  have h := free_lower hν hm hc hp hn hb
  refine ⟨{v | ∃ b : ℝ, 0 < b ∧ ∀ j : ℕ, b*(1/((j:ℝ)+1)) ≤ freeLag ν g v j},?_,
    fun _ hv => hv⟩
  intro hz
  obtain ⟨v,hv,hv'⟩ := (h.and (ae_iff.mpr
    (show ν {v | ¬ ¬ ∃ b : ℝ, 0 < b ∧ ∀ j : ℕ, b*(1/((j:ℝ)+1)) ≤ freeLag ν g v j} = 0
      by simpa only [not_not] using hν hz))).exists
  exact hv' hv

end Kpz.ModeExclusion
