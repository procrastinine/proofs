module

public import Quench.Thermal.Sites

/-!
# The envelope passes to a midpoint limit

The convergence on spatial tests and an integrable bound imply the
pointwise inequality at every nonzero separation. A normalized smooth
bump localizes any putative violation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real ContDiff

namespace Quench.Thermal

theorem pointwise_of_tests {F G : ℝ → ℝ} {r : ℝ} (hf : Continuous F)
    (hg : ContinuousAt G r) (hi : Integrable G)
    (ht : ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → (∀ s, 0 ≤ f s) →
      (∫ s, F s * f s) ≤ ∫ s, G s * f s) :
    F r ≤ G r := by
  by_contra! hn
  obtain ⟨a,ha,ha'⟩ := exists_between hn
  obtain ⟨d,hd,hd'⟩ := exists_between ha'
  have he : ∀ᶠ s in 𝓝 r, G s < a ∧ d < F s :=
    (hg.tendsto.eventually (gt_mem_nhds ha)).and (hf.continuousAt.tendsto.eventually (lt_mem_nhds hd'))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  let ψ : ContDiffBump r := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  let f := ψ.normed volume
  have hc : Continuous f := (show ContDiff ℝ ∞ f from ψ.contDiff_normed).continuous
  have hk : HasCompactSupport f := ψ.hasCompactSupport_normed
  have hm : ∫ s, f s = 1 := ψ.integral_normed
  have hj : Integrable f := ψ.integrable_normed
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc
  have hh (s) (hs : f s ≠ 0) : G s < a ∧ d < F s := by
    have hh : s ∈ tsupport (ψ.normed volume) := subset_closure hs
    rw [ContDiffBump.tsupport_normed_eq] at hh
    exact hδ' hh
  have h₁ : d ≤ ∫ s, F s * f s := by
    have hfi := (hf.mul hc).integrable_of_hasCompactSupport (μ := volume) hk.mul_left
    rw [← mul_one d,← hm,← integral_const_mul]
    refine integral_mono (hj.const_mul _) hfi (fun s => ?_)
    by_cases hs : f s = 0
    · simp [hs]
    exact mul_le_mul_of_nonneg_right (hh _ hs).2.le (ψ.nonneg_normed _)
  have h₂ : (∫ s, G s * f s) ≤ a := by
    rw [← mul_one a,← hm,← integral_const_mul]
    refine integral_mono (hi.mul_bdd hc.aestronglyMeasurable (ae_of_all _ hC))
      (hj.const_mul _) (fun s => ?_)
    by_cases hs : f s = 0
    · simp [hs]
    exact mul_le_mul_of_nonneg_right (hh _ hs).1.le (ψ.nonneg_normed _)
  exact (not_le.mpr hd) (h₁.trans ((ht f ψ.contDiff_normed hk ψ.nonneg_normed).trans h₂))

variable {ν : ℕ → Measure Lab} {σ : ℕ → ℝ → FiniteMeasure ℝ}
  {N : ℕ → ℝ} {A c b θ r : ℝ} {μ : Measure Lab} {f : ℝ → ℝ}

theorem ae_off_origin : ∀ᵐ r : ℝ, r ≠ 0 := by rw [ae_iff];simp

theorem spaceBound_continuous (A c b : ℝ) (hr : r ≠ 0) :
    ContinuousAt (spaceBound A c b) r := by
  unfold spaceBound axisWeight
  have hp := continuous_id'.abs.continuousAt.rpow_const (p := -b/2)
    (Or.inl (abs_pos.mpr hr).ne')
  exact continuousAt_const.mul ((continuousAt_const.add hp).mul (by fun_prop))

theorem Chain.test_bound (h : Chain ν σ N A c b) [IsFiniteMeasureOnCompacts μ]
    (hl : CompactLimit ν atTop μ) (hθ : θ ∈ Ioo 0 (2*π)) (hs : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) (hn : ∀ s, 0 ≤ f s) :
    |∫ r, pair μ r θ * f r| ≤ ∫ r, spaceBound A c b r * angleBound b θ * f r := by
  let G := fun r => spaceBound A c b r * angleBound b θ
  have hi : Integrable G := (spaceBound_integrable A h.rate h.local_power).mul_const _
  have hc := hs.continuous
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc
  have hj (i : ℕ) : Integrable (fun r => G r * f (sitePoint (N i) r)) :=
    hi.mul_bdd (hc.measurable.comp (sitePoint_measurable _)).aestronglyMeasurable
      (ae_of_all _ fun _ => hC _)
  have ht : Tendsto (fun i => ∫ r, G r * f (sitePoint (N i) r)) atTop
      (𝓝 (∫ r, G r * f r)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun i => (hj i).aestronglyMeasurable)
      (.of_forall fun i => ae_of_all _ fun r => ?_) (hi.norm.mul_const C)
      (ae_of_all _ fun r => (hc.continuousAt.tendsto.comp (sitePoint_tendsto h.diverges r)).const_mul _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  refine le_of_tendsto_of_tendsto' (h.cell_limit hl hθ hs hk).abs ht (fun i => ?_)
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hj i) ?_
  filter_upwards [ae_off_origin] with r hr
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn _)]
  exact mul_le_mul_of_nonneg_right (h.cell i hr hθ) (hn _)

theorem Chain.limit_bound (h : Chain ν σ N A c b) [IsFiniteMeasureOnCompacts μ]
    (hl : CompactLimit ν atTop μ) (hθ : θ ∈ Ioo 0 (2*π)) (hr : r ≠ 0) :
    |pair μ r θ| ≤ spaceBound A c b r * angleBound b θ := by
  have hc := (h.limit_moments hl).spatial_continuous hθ
  have hg := (spaceBound_continuous A c b hr).mul_const (angleBound b θ)
  have hi := (spaceBound_integrable A h.rate h.local_power).mul_const (angleBound b θ)
  rw [abs_le]
  constructor
  · apply neg_le.mp
    refine pointwise_of_tests hc.neg hg hi (fun f hs hk hn => ?_)
    simp only [Pi.neg_apply,neg_mul,integral_neg]
    exact (neg_le_abs _).trans (h.test_bound hl hθ hs hk hn)
  · exact pointwise_of_tests hc hg hi (fun f hs hk hn =>
      (le_abs_self _).trans (h.test_bound hl hθ hs hk hn))

theorem Chain.limit_integrable (h : Chain ν σ N A c b) [IsFiniteMeasureOnCompacts μ]
    (hl : CompactLimit ν atTop μ) (hθ : θ ∈ Ioo 0 (2*π)) :
    Integrable (fun r => pair μ r θ) := by
  refine ((spaceBound_integrable A h.rate h.local_power).mul_const (angleBound b θ)).mono'
    ((h.limit_moments hl).spatial_continuous hθ).aestronglyMeasurable ?_
  exact ae_off_origin.mono fun _ hr => h.limit_bound hl hθ hr

end Quench.Thermal
end
