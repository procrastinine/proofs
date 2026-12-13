module

public import Quench.Thermal.Equicontinuity

/-!
# Agreement of the two limits at positive separation

Angular regularity gives a pointwise limit from the transfer expansion.
Spatial packets give a distributional limit from the midpoint spectrum.
After integration against a common test, continuity identifies these
limits at every positive separation and interior angle.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real ContDiff

namespace Quench.Thermal

variable {ν : ℕ → Measure Lab} {σ : ℕ → ℝ → FiniteMeasure ℝ}
    {N : ℕ → ℝ} {A c b θ : ℝ} {ρ : ℕ → Measure Transfer}
    {τ : Measure Transfer} {μ : Measure Lab} {f : ℝ → ℝ}

theorem Expansion.transfer_test (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    [IsFiniteMeasureOnCompacts τ] (hl : CompactLimit ρ atTop τ)
    (hθ : θ ∈ Ioo 0 (2*π)) (hf : NullTest f) :
    Tendsto (fun i => testedSites (ν i) (N i) θ f) atTop
      (𝓝 (∫ r : ℝ, spatial τ θ r * (f r:ℂ))) := by
  have hi (i : ℕ) : Integrable (fun r : ℝ => midpoint (ν i) (sitePoint (N i) r) θ *
      (f (sitePoint (N i) r):ℂ)) := by
    simp only [(h.reflection i).real,← ofReal_mul]
    exact (h.cell_test_integrable i hθ hf.smooth.continuous hf.compact).ofReal
  have he (i : ℕ) : testedSites (ν i) (N i) θ f =
      ∫ r : ℝ, midpoint (ν i) (sitePoint (N i) r) θ * (f (sitePoint (N i) r):ℂ) :=
    latticeSum_cells (h.pos i) (hi i)
  simp only [he]
  obtain ⟨M,hM⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
  have hj := ((spaceBound_integrable A h.rate h.local_power).mul_const
    (angleBound b θ)).mul_const M
  refine tendsto_integral_of_dominated_convergence _ (fun i => (hi i).aestronglyMeasurable)
    hj (fun i => ?_) (ae_of_all _ fun r => ?_)
  · filter_upwards [ae_off_origin] with r hr
    rw [norm_mul,(h.reflection i).real,norm_real,norm_real]
    exact mul_le_mul (h.cell i hr hθ) (hM _) (norm_nonneg _)
      (mul_pos (spaceBound_pos h.amplitude _ _ _) (angleBound_pos _ _)).le
  rcases lt_or_ge 0 r with hr|hr
  · exact (e.point_value h hl hr hθ).mul ((continuous_ofReal.comp
      hf.smooth.continuous).continuousAt.tendsto.comp (sitePoint_tendsto h.diverges r))
  have hz (u : ℝ) (hu : u ≤ 0) : f u = 0 := image_eq_zero_of_notMem_tsupport fun hs =>
    (not_lt.mpr hu) (hf.positive hs)
  rw [hz r hr,ofReal_zero,mul_zero]
  exact tendsto_const_nhds.congr (fun i => by rw [hz _ ((sitePoint_le (h.pos i) r).trans hr),
    ofReal_zero,mul_zero])

theorem Expansion.agreement (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    [IsFiniteMeasureOnCompacts τ] [IsFiniteMeasureOnCompacts μ]
    (hl : CompactLimit ρ atTop τ) (hm : CompactLimit ν atTop μ)
    (hθ : θ ∈ Ioo 0 (2*π)) {r : ℝ} (hr : 0 < r) :
    spatial τ θ r = midpoint μ r θ := by
  let F := fun t : ℝ => spatial τ θ t
  let G := fun t : ℝ => midpoint μ t θ
  have ht := e.limit_growth h hl
  have hc : ContinuousOn F (Ioi 0) := fun t h₀ =>
    ((ht.analytic θ (z := t) h₀).continuousAt.comp
      continuous_ofReal.continuousAt).continuousWithinAt
  have hd : ContinuousOn G (Ioi 0) := by
    have he : G = (fun t : ℝ => (pair μ t θ:ℂ)) := funext fun _ => (h.limit_reflections hm).real _ _
    rw [he]
    exact (continuous_ofReal.comp ((h.limit_moments hm).spatial_continuous hθ)).continuousOn
  have ha : ∀ᵐ t : ℝ, t ∈ Ioi (0:ℝ) → (F-G) t = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hc.sub hd).locallyIntegrableOn measurableSet_Ioi)
    intro f hs hk hp
    have hf : NullTest f := ⟨hs,hk,hp⟩
    simp only [real_smul,Pi.sub_apply,mul_sub]
    rw [integral_sub (hf.mul_integrable hc) (hf.mul_integrable hd)]
    apply sub_eq_zero.mpr
    have hu := tendsto_nhds_unique (e.transfer_test h hl hθ hf) (h.sites_limit hm hθ hs hk)
    simpa only [F,G,mul_comm (↑(f _):ℂ)] using hu
  have he : EqOn F G (Ioi 0) := by
    refine Measure.eqOn_of_ae_eq (μ := volume) ?_ hc hd
      (by rw [isOpen_Ioi.interior_eq];exact subset_closure)
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae ha] with t ht hv
    exact sub_eq_zero.mp (hv ht)
  exact he hr

end Quench.Thermal
end
