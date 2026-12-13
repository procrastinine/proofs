module

public import Quench.Thermal.Interior

/-!
# A mode profile identifies every interior midpoint value

The limit from a midpoint spectrum is continuous at interior angles.
Its Fourier coefficients in angle are continuous at nonzero spatial
separation by the integrable bound. Thus a comparison with any regular
cylinder can use all measured modes without a continuity assumption at
the seam of the midpoint limit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real

namespace Quench.Thermal

variable {ν : ℕ → Measure Lab} {σ : ℕ → ℝ → FiniteMeasure ℝ}
  {N : ℕ → ℝ} {A c b r x : ℝ} {μ : Measure Lab} {C : ℝ → ℝ → ℝ}

theorem MidpointPair.samples (h : MidpointPair μ C) (hs : Reflections μ) :
    sample (pair μ) = sample C := by
  funext κ m
  refine integral_congr_ae ?_
  filter_upwards [ae_off_origin] with r hr
  refine congrArg (Real.cos (κ*r) * ·) (integral_congr_ae ?_)
  filter_upwards [ae_angle] with θ hθ
  rw [Complex.ofReal_inj.mp ((hs.real r θ).symm.trans (h r hr θ hθ))]

variable [IsFiniteMeasureOnCompacts μ]

theorem Chain.open_coefficient_integrable (h : Chain ν σ N A c b)
    (hl : CompactLimit ν atTop μ) (m : ℕ) :
    Integrable (fun r => coefficient (pair μ r) m) :=
  ((h.limit_pair_integrable hl).mul_bdd
    (show AEStronglyMeasurable (fun p : Lab => Real.cos (m*p.2)) (volume.prod circle) by fun_prop)
    (ae_of_all _ fun _ => Real.abs_cos_le_one _)).integral_prod_left

theorem Chain.section_bound (h : Chain ν σ N A c b)
    (hl : CompactLimit ν atTop μ) (hr : r ≠ 0) :
    Integrable (pair μ r) circle := by
  have _ := (h.limit_moments hl).finite
  exact ((angleBound_integrable h.local_power).const_mul (spaceBound A c b r)).mono'
    ((pair_measurable μ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_angle.mono fun _ hθ => h.limit_bound hl hθ hr)

theorem Chain.open_coefficient_continuous (h : Chain ν σ N A c b)
    (hl : CompactLimit ν atTop μ) (hr : r ≠ 0) (m : ℕ) :
    ContinuousAt (fun s => coefficient (pair μ s) m) r := by
  let M := spaceBound A c b r + 1
  have hv : ∀ᶠ s in 𝓝 r, spaceBound A c b s < M :=
    (spaceBound_continuous A c b hr).tendsto.eventually (gt_mem_nhds (lt_add_one _))
  have hw : ∀ᶠ s in 𝓝 r, s ≠ 0 := isOpen_ne_fun continuous_id' continuous_const |>.mem_nhds hr
  refine continuousAt_of_dominated (F := fun s θ => pair μ s θ * Real.cos (m*θ))
    (hw.mono fun s hs => (h.section_bound hl hs).aestronglyMeasurable.mul (by fun_prop))
    ?_ ((angleBound_integrable h.local_power).const_mul M) ?_
  · filter_upwards [hv,hw] with s hs hs'
    filter_upwards [ae_angle] with θ hθ
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans
      ((h.limit_bound hl hθ hs').trans (mul_le_mul_of_nonneg_right hs.le (angleBound_pos _ _).le))
  · filter_upwards [ae_angle] with θ hθ
    exact ((h.limit_moments hl).spatial_continuous hθ).continuousAt.mul_const _

theorem Chain.coefficient_eq (h : Chain ν σ N A c b) (hl : CompactLimit ν atTop μ)
    (hc : RegularCylinder C) (he : sample (pair μ) = sample C) (hr : r ≠ 0) (m : ℕ) :
    coefficient (pair μ r) m = coefficient (C r) m := by
  have hi := h.open_coefficient_integrable hl m
  apply sub_eq_zero.mp
  refine cosine_zero_ext (f := fun t => coefficient (pair μ t) m - coefficient (C t) m)
    (hi.sub (hc.coefficient_integrable m))
    (fun t => by rw [(h.limit_reflections hl).spatial,hc.spatial]) (fun κ => ?_)
    ((h.open_coefficient_continuous hl hr m).sub (hc.coefficient_continuous hr m))
  simp only [mul_sub]
  have hj : Integrable (fun r => Real.cos (κ*r) * coefficient (pair μ r) m) :=
    hi.bdd_mul (by fun_prop) (ae_of_all _ fun _ => Real.abs_cos_le_one _)
  rw [integral_sub hj (hc.sample_integrable κ m)]
  exact sub_eq_zero.mpr (congrFun (congrFun he κ) m)

theorem Chain.identifies (h : Chain ν σ N A c b) (hl : CompactLimit ν atTop μ)
    (hc : RegularCylinder C) (he : sample (pair μ) = sample C) : MidpointPair μ C := by
  intro r hr θ hθ
  rw [(h.limit_reflections hl).real,Complex.ofReal_inj]
  have hh := h.section_bound hl hr
  have hi : Integrable (C r) circle :=
    ((hc.section_continuous hr).intervalIntegrable 0 (2*π)).1
  have hp : ContinuousOn (pair μ r) (Ioo 0 (2*π)) := by
    intro t ht
    exact (((h.limit_moments hl).pair_continuous r ht).comp (f := fun s => (r,s))
      (by fun_prop)).continuousWithinAt
  apply sub_eq_zero.mp
  refine coefficient_zero_interior (f := fun t => pair μ r t - C r t)
    (hh.sub hi) (hp.sub (hc.section_continuous hr).continuousOn)
    (fun t => by rw [(h.limit_reflections hl).temporal,hc.temporal r hr]) (fun m => ?_) θ hθ
  have hj : Integrable (fun t => pair μ r t * Real.cos (m*t)) circle :=
    hh.mul_bdd (by fun_prop) (ae_of_all _ fun _ => Real.abs_cos_le_one _)
  simp only [coefficient,sub_mul]
  rw [integral_sub hj (hc.section_integrable hr m)]
  exact sub_eq_zero.mpr (h.coefficient_eq hl hc he hr m)

theorem Chain.midpoint_iff (h : Chain ν σ N A c b) (hl : CompactLimit ν atTop μ)
    (hx : 0 < x) (hx' : x < 1) :
    ThermalLimit σ (profile x) ↔ MidpointPair μ (normalized x) := by
  rw [ThermalLimit,← cylinder_criterion hx hx' σ]
  refine ⟨fun ht => h.identifies hl (normalized_regular hx hx') ?_,fun he k κ hk m => ?_⟩
  · funext κ m
    exact tendsto_nhds_unique (h.cylinder_limit hl (fun _ => κ) _ tendsto_const_nhds m)
      (ht (fun _ => κ) _ tendsto_const_nhds m)
  rw [← he.samples (h.limit_reflections hl)]
  exact h.cylinder_limit hl k κ hk m

theorem Chain.product_iff (h : Chain ν σ N A c b) (hl : CompactLimit ν atTop μ)
    (hx : 0 < x) (hx' : x < 1) : ThermalLimit σ (profile x) ↔ NullProduct μ x := by
  have ht := h.limit_moments hl
  have _ := ht.finite
  rw [h.midpoint_iff hl hx hx']
  refine ⟨fun hm => ?_,fun hp r _ _ hθ => hp.midpoint ht hx hx' r hθ⟩
  have he : Agree (normalized x) (normalized x) := fun _ _ _ _ => rfl
  exact (nullProduct_joint hx hx').mpr (hm.jointFourier ⟨hm.momentum hx ht he,ht⟩ he)

end Quench.Thermal
end
