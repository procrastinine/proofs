module

public import Quench.Thermal.Kubo

/-!
# A survival formula for a family of thermal readings

A finite measure on pairs of delays and displacements determines a
real-time response. Its integer harmonics are just mixed Laplace and
cosine transforms of the same measure. No independence or density of
the two coordinates is needed.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real

namespace Quench.Thermal

variable {Ω : Type*} [MeasurableSpace Ω]

def contribution (u r : Ω → ℝ) (z : ℝ × ℝ) (ω : Ω) :=
  if |z.2| < u ω then cos (z.1 * r ω) else 0

def survival (ρ : Measure Ω) (u r : Ω → ℝ) (z : ℝ × ℝ) :=
  ∫ ω, contribution u r z ω ∂ρ

def mixed (ρ : Measure Ω) (u r : Ω → ℝ) (κ : ℝ) (m : ℕ) :=
  ∫ ω, decay m (u ω) * cos (κ * r ω) ∂ρ

structure DelayLaw (ρ : Measure Ω) (u r : Ω → ℝ) : Prop where
  delay : Measurable u
  offset : Measurable r
  positive : ∀ᵐ ω ∂ρ, 0 < u ω
  atomless : ∀ a, ∀ᵐ ω ∂ρ, u ω ≠ a

variable {ρ : Measure Ω} {u r : Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem contribution_bound (u r : Ω → ℝ) (z : ℝ × ℝ) (ω : Ω) :
    ‖contribution u r z ω‖ ≤ 1 := by
  unfold contribution
  split_ifs
  · exact abs_cos_le_one _
  · simp

theorem DelayLaw.measurable (h : DelayLaw ρ u r) (z) : Measurable (contribution u r z) :=
  Measurable.ite (measurableSet_lt measurable_const h.delay)
    ((measurable_const.mul h.offset).cos) measurable_const

omit [MeasurableSpace Ω] in
theorem contribution_continuousAt {z : ℝ × ℝ} {ω : Ω} (h : u ω ≠ |z.2|) :
    ContinuousAt (fun y => contribution u r y ω) z := by
  have ht := (continuous_snd.abs : Continuous (fun p : ℝ × ℝ => |p.2|)).tendsto z
  rcases lt_or_gt_of_ne h with hp|hp
  · refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [ht.eventually (lt_mem_nhds hp)] with y hy
    exact (ite_eq_right (not_lt.mpr (le_of_lt hy))).symm
  · refine (show ContinuousAt (fun z : ℝ × ℝ => cos (z.1 * r ω)) z by fun_prop).congr ?_
    filter_upwards [ht.eventually (gt_mem_nhds hp)] with y hy
    exact (ite_eq_left hy).symm

variable [IsFiniteMeasure ρ]

theorem DelayLaw.continuous (h : DelayLaw ρ u r) : Continuous (survival ρ u r) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  refine continuousAt_of_dominated (F := contribution u r)
    (.of_forall fun y => (h.measurable y).aestronglyMeasurable)
    (.of_forall fun y => ae_of_all _ (contribution_bound u r y)) (integrable_const _) ?_
  filter_upwards [h.atomless |z.2|] with ω hω
  exact contribution_continuousAt hω

theorem DelayLaw.trace (h : DelayLaw ρ u r) (κ : ℝ) :
    Trace (fun t => survival ρ u r (κ,t)) := by
  refine ⟨h.continuous.comp (continuous_const.prodMk continuous_id),
    fun t => by simp [survival,contribution],ρ.real univ, fun t => ?_⟩
  have hn := norm_integral_le_of_norm_le (integrable_const (μ := ρ) (1:ℝ))
    (f := contribution u r (κ,t)) (ae_of_all _ (contribution_bound _ _ _))
  simpa [Real.norm_eq_abs,survival] using hn

omit [IsFiniteMeasure ρ] in
theorem DelayLaw.initial (h : DelayLaw ρ u r) (κ : ℝ) :
    survival ρ u r (κ,0) = ∫ ω, cos (κ * r ω) ∂ρ := by
  apply integral_congr_ae
  filter_upwards [h.positive] with ω hω
  simp only [contribution,abs_zero,ite_eq_left hω]

omit [MeasurableSpace Ω] in
private theorem contribution_laplace {a : ℝ} (ha : 0 < a)
    (κ : ℝ) {ω : Ω} (hu : 0 < u ω) :
    (∫ t in Ioi (0:ℝ), decay a t * contribution u r (κ,t) ω) =
      (1/a - decay a (u ω) / a) * cos (κ*r ω) := by
  have he : (∫ t in Ioi (0:ℝ), decay a t * contribution u r (κ,t) ω) =
      ∫ t in Ioi (0:ℝ), (Iio (u ω)).indicator (fun t => decay a t * cos (κ*r ω)) t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    simp only [contribution,abs_of_pos (show 0 < t from ht),indicator,mem_Iio,mul_ite,mul_zero]
  rw [he,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,integral_mul_const,
    ← Ioi_sdiff_Ici,setIntegral_sdiff measurableSet_Ici (decay_integrable ha 0)
      (Ici_subset_Ioi.mpr hu),integral_Ici_eq_integral_Ioi,decay_integral ha,decay_integral ha,
    show decay a 0 = 1 by simp [decay]]

theorem DelayLaw.harmonic (h : DelayLaw ρ u r) (κ : ℝ) (m : ℕ) :
    harmonic (fun t => survival ρ u r (κ,t)) m = mixed ρ u r κ m := by
  by_cases hm : m = 0
  · simp only [hm,harmonic_zero,h.initial,mixed,decay,Nat.cast_zero,neg_zero,zero_mul,exp_zero,one_mul]
  have ha : 0 < (m:ℝ) := by positivity
  let F (t : ℝ) (ω : Ω) := decay m t * contribution u r (κ,t) ω
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0:ℝ))).prod ρ) := by
    refine ((decay_integrable ha 0).mul_prod (integrable_const (1:ℝ))).mono' ?_
      (ae_of_all _ fun q => ?_)
    · have hb : Measurable (fun q : ℝ × Ω => contribution u r (κ,q.1) q.2) :=
        Measurable.ite (measurableSet_lt ((continuous_id.abs.measurable).comp measurable_fst) (h.delay.comp measurable_snd))
          ((measurable_const.mul (h.offset.comp measurable_snd)).cos) measurable_const
      exact ((show Measurable (fun q : ℝ × Ω => decay m q.1) by unfold decay;fun_prop).mul
        hb).aestronglyMeasurable
    · simp only [Function.uncurry,F,norm_mul,Real.norm_of_nonneg (decay_pos _ _).le,mul_one]
      exact mul_le_of_le_one_right (decay_pos _ _).le (contribution_bound _ _ _ _)
  have he : laplaceSample (fun t => survival ρ u r (κ,t)) m =
      ∫ ω, (∫ t in Ioi (0:ℝ), F t ω) ∂ρ := by
    rw [← integral_integral_swap hi]
    simp only [F,integral_const_mul,survival,laplaceSample]
  have hc : Integrable (fun ω => cos (κ*r ω)) ρ :=
    (integrable_const (1:ℝ)).mono' ((measurable_const.mul h.offset).cos.aestronglyMeasurable)
      (ae_of_all _ fun _ => abs_cos_le_one _)
  have hh : Integrable (fun ω => ∫ t in Ioi (0:ℝ), F t ω) ρ := hi.integral_prod_right
  rw [Thermal.harmonic,ite_eq_right hm,h.initial,he,← integral_const_mul,
    ← integral_sub hc (hh.const_mul _)]
  apply integral_congr_ae
  filter_upwards [h.positive] with ω hω
  simp only [F,contribution_laplace ha κ hω]
  field_simp
  ring

theorem DelayLaw.criterion (h : DelayLaw ρ u r) (σ : ℕ → ℝ → FiniteMeasure ℝ) :
    (∀ (k : ℕ → ℝ) (κ : ℝ), Tendsto k atTop (𝓝 κ) → ∀ m,
      Tendsto (fun i => coefficient (equilibrium (σ i (k i))) m) atTop (𝓝 (mixed ρ u r κ m))) ↔
      LocallyUniform (fun i y => cosine (σ i y.1) y.2) (survival ρ u r) := by
  rw [← equilibrium_criterion h.continuous h.trace]
  simp only [h.harmonic]

end Quench.Thermal
end
