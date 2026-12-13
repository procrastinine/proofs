module

public import Quench.Thermal.Mode

/-!
# Equilibrium harmonics from compact midpoint limits

The power at coincident points is integrated over both coordinates.
This is why powers up to, but excluding, two are allowed even though
a single time slice could have a nonintegrable spatial singularity.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real

namespace Quench.Thermal

def spatialMode (C : ℝ → ℝ → ℝ) (κ θ : ℝ) := ∫ r, C r θ * Real.cos (κ*r)

variable {ν : ℕ → Measure Lab} {σ : ℕ → ℝ → FiniteMeasure ℝ}
  {N k : ℕ → ℝ} {A c b θ κ : ℝ} {μ : Measure Lab}

theorem ae_angle : ∀ᵐ θ ∂circle, θ ∈ Ioo 0 (2*π) := by
  rw [circle,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact ae_restrict_mem measurableSet_Ioo

theorem pair_measurable (μ : Measure Lab) [IsFiniteMeasure μ] :
    Measurable (Function.uncurry (pair μ)) := by
  have hs : StronglyMeasurable (fun p : Lab × Lab => midpointWave p.1.1 p.1.2 p.2) := by
    unfold midpointWave
    fun_prop
  exact Complex.measurable_re.comp (hs.integral_prod_right' (ν := μ)).measurable

theorem Chain.limit_pair_integrable (h : Chain ν σ N A c b) [IsFiniteMeasureOnCompacts μ]
    (hl : CompactLimit ν atTop μ) :
    Integrable (Function.uncurry (pair μ)) (volume.prod circle) := by
  have _ := (h.limit_moments hl).finite
  refine ((spaceBound_integrable A h.rate h.local_power).mul_prod
    (angleBound_integrable h.local_power)).mono' (pair_measurable μ).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_off_origin,
    Measure.quasiMeasurePreserving_snd.ae ae_angle] with q hr hθ
  exact h.limit_bound hl hθ hr

theorem Chain.cell_mode_integrable (h : Chain ν σ N A c b) (i : ℕ) (κ : ℝ)
    (hθ : θ ∈ Ioo 0 (2*π)) :
    Integrable (fun r => pair (ν i) (sitePoint (N i) r) θ *
      Real.cos (κ * sitePoint (N i) r)) :=
  (h.cell_integrable i hθ).mul_bdd
    (((show Continuous (fun s => Real.cos (κ*s)) by fun_prop).measurable.comp
      (sitePoint_measurable _)).aestronglyMeasurable) (ae_of_all _ fun _ => Real.abs_cos_le_one _)

theorem Chain.sites_mode (h : Chain ν σ N A c b) (i : ℕ) (κ : ℝ)
    (hθ : θ ∈ Ioo 0 (2*π)) :
    sitesMode (ν i) (N i) κ θ = ∫ r, pair (ν i) (sitePoint (N i) r) θ *
      Real.cos (κ * sitePoint (N i) r) := by
  have hh := integral_sites (F := fun j => pair (ν i) (j/N i) θ * Real.cos (κ*(j/N i)))
    (h.pos i) (h.cell_mode_integrable i κ hθ)
  simpa only [sitesMode,sitePoint,RCLike.ofReal_real_eq_id,id_eq,mul_comm (pair _ _ _)] using hh.symm

theorem Chain.mode_bound (h : Chain ν σ N A c b) (i : ℕ) (κ : ℝ)
    (hθ : θ ∈ Ioo 0 (2*π)) :
    ‖sitesMode (ν i) (N i) κ θ‖ ≤ (∫ r, spaceBound A c b r) * angleBound b θ := by
  rw [h.sites_mode i κ hθ,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((spaceBound_integrable A h.rate h.local_power).mul_const _) ?_
  filter_upwards [ae_off_origin] with r hr
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans (h.cell i hr hθ)

theorem Chain.mode_limit (h : Chain ν σ N A c b) [IsFiniteMeasureOnCompacts μ]
    (hl : CompactLimit ν atTop μ) (hθ : θ ∈ Ioo 0 (2*π)) (hk : Tendsto k atTop (𝓝 κ)) :
    Tendsto (fun i => sitesMode (ν i) (N i) (k i) θ) atTop (𝓝 (spatialMode (pair μ) κ θ)) := by
  simp only [h.sites_mode _ _ hθ]
  exact mode_convergence ((spaceBound_integrable A h.rate h.local_power).mul_const (angleBound b θ))
    (fun r => (mul_pos (spaceBound_pos h.amplitude _ _ r) (angleBound_pos b θ)).le)
    (fun i => h.cell_integrable i hθ)
    (fun i => ae_off_origin.mono fun _ hr => h.cell i hr hθ)
    (h.limit_integrable hl hθ) (ae_off_origin.mono fun _ hr => h.limit_bound hl hθ hr)
    h.diverges hk (fun _ hs ht => h.cell_limit hl hθ hs ht)

theorem sample_swap {C : ℝ → ℝ → ℝ} (hi : Integrable (Function.uncurry C) (volume.prod circle))
    (κ : ℝ) (m : ℕ) : sample C κ m = coefficient (spatialMode C κ) m := by
  have hh : Integrable (Function.uncurry fun r θ => C r θ *
      Real.cos (κ*r) * Real.cos (m*θ)) (volume.prod circle) :=
    (hi.mul_bdd (show AEStronglyMeasurable
      (fun p : Lab => Real.cos (κ*p.1)) (volume.prod circle) by fun_prop)
      (ae_of_all _ fun _ => Real.abs_cos_le_one _)).mul_bdd (show AEStronglyMeasurable
      (fun p : Lab => Real.cos (m*p.2)) (volume.prod circle) by fun_prop)
      (ae_of_all _ fun _ => Real.abs_cos_le_one _)
  have he := integral_integral_swap hh
  conv_lhs at he => simp only [mul_right_comm (C _ _) (Real.cos (κ*_)),integral_mul_const]
  simp only [integral_mul_const] at he
  simpa only [sample,coefficient,spatialMode,mul_comm (Real.cos (κ*_))] using he

theorem Chain.cylinder_limit (h : Chain ν σ N A c b) [IsFiniteMeasureOnCompacts μ]
    (hl : CompactLimit ν atTop μ) : CylinderLimit σ (pair μ) := by
  intro k κ hk m
  rw [sample_swap (h.limit_pair_integrable hl)]
  have he : ∀ᵐ θ ∂circle, ∀ i, equilibrium (σ i (k i)) θ = sitesMode (ν i) (N i) (k i) θ :=
    ae_all_iff.mpr fun i => h.reading _ _
  refine tendsto_integral_of_dominated_convergence _ (fun i =>
      (equilibrium_integrable (σ i (k i) : Measure ℝ)).aestronglyMeasurable.mul (by fun_prop))
    ((angleBound_integrable h.local_power).const_mul (∫ r, spaceBound A c b r))
    (fun i => ?_) ?_
  · filter_upwards [he,ae_angle] with θ hi hθ
    rw [hi,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans
      (h.mode_bound _ _ hθ)
  · filter_upwards [he,ae_angle] with θ hi hθ
    simp only [hi]
    exact (h.mode_limit hl hθ hk).mul_const _

end Quench.Thermal
end
