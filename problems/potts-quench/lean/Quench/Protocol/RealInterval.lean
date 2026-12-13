module

public import Quench.Protocol.Strip
public import Mathlib.Analysis.Complex.HasPrimitives

/-!
# Restricted real amplitudes determine the strip

Taking an analytic primitive replaces pointwise real convergence by
a uniform bound on a real interval. Propagate the primitive into the
strip, then differentiate there. No equicontinuity of the amplitudes
on the real line is needed in this direction.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

open MeasureTheory

variable {ι : Type*} {l : Filter ι} {F G : ι → ℂ → ℂ} {w : ℂ}
  {r d K x : ℝ}

theorem primitive_bound {f g : ℂ → ℂ} (hg : ∀ z, HasDerivAt g (f z) z)
    (hz : g 0 = 0) (hb : ∀ z ∈ slab (-d) 0, ‖f z‖ ≤ K) (hd : 0 < d)
    (hw : w ∈ slab (-d) 0) : ‖g w‖ ≤ K * ‖w‖ := by
  have h₀ : 0 ∈ slab (-d) 0 := by simp [slab,hd.le]
  have hh := (slab_convex (-d) 0).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hg z).differentiableAt) (fun z h => (hg z).deriv.symm ▸ hb z h) h₀ hw
  simpa [hz] using hh

theorem primitive_segment {f g : ℂ → ℂ} (hg : ∀ z, HasDerivAt g (f z) z)
    (hz : g 0 = 0) (hf : Continuous f) (hx : |x| ≤ r) :
    ‖g x‖ ≤ ∫ y in Icc (-r) r, ‖f y‖ := by
  have hr := (abs_nonneg x).trans hx
  have hc := hf.comp Complex.continuous_ofReal
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (fun y _ => (hg ↑y).comp_ofReal) (hc.intervalIntegrable _ _)
  simp only [ofReal_zero,hz,sub_zero] at he
  rw [← he]
  exact intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
    (setIntegral_mono_set (hc.norm.integrableOn_Icc)
      (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ hy =>
        uIcc_subset_Icc ⟨neg_nonpos.mpr hr,hr⟩ (abs_le.mp hx) (uIoc_subset_uIcc hy)))

theorem segment_limit [l.IsCountablyGenerated] (hd : ∀ i, Differentiable ℂ (F i))
    (hb : ∀ᶠ i in l, ∀ z ∈ slab (-d) 0, ‖F i z‖ ≤ K) (hp : 0 < d)
    (ht : ∀ x : ℝ, |x| ≤ r → Tendsto (fun i => F i x) l (𝓝 0)) :
    Tendsto (fun i => ∫ y in Icc (-r) r, ‖F i y‖) l (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Icc (-r) r)
  have hu : Tendsto (fun i => ∫ y, ‖F i y‖ ∂μ) l (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K)
      (.of_forall fun i => ((hd i).continuous.comp continuous_ofReal).norm.aestronglyMeasurable)
      ?_ (integrable_const K) ?_
    · filter_upwards [hb] with i hi
      exact ae_of_all _ fun y => by
        rw [norm_norm]
        exact hi y (by simp [slab,hp.le])
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact tendsto_zero_iff_norm_tendsto_zero.mp (ht y (abs_le.mpr hy))
  simpa [μ] using hu

theorem real_interval_center [l.NeBot] [l.IsCountablyGenerated]
    (hd : ∀ i, Differentiable ℂ (F i)) (hr : 0 < r) (hrd : r ≤ d) (hK : 0 ≤ K)
    (hb : ∀ᶠ i in l, ∀ z ∈ slab (-d) 0, ‖F i z‖ ≤ K)
    (ht : ∀ x : ℝ, |x| ≤ r → Tendsto (fun i => F i x) l (𝓝 0))
    (hw : w ∈ strip (-d) 0) : Tendsto (fun i => F i w) l (𝓝 0) := by
  choose G hz hg using fun i => (hd i).isExactOn_univ.with_val_at 0 0
  have hG (i) (z) := hg i z (mem_univ _)
  have hD (i) : Differentiable ℂ (G i) := fun z => (hG i z).differentiableAt
  have hp := hr.trans_le hrd
  have hB : ∀ᶠ i in l, ∀ z ∈ slab (-d) 0, ‖G i z‖ ≤ K*‖z‖ :=
    hb.mono fun i hi _ hw => primitive_bound (hG i) (hz i) hi hp hw
  have hT : ∀ δ > 0, ∀ᶠ i in l, ∀ x : ℝ, |x| ≤ r → ‖G i x‖ ≤ δ := by
    intro δ hδ
    filter_upwards [(segment_limit hd hb hp ht).eventually (gt_mem_nhds hδ)] with i hi
    exact fun _ hx => (primitive_segment (hG i) (hz i) (hd i).continuous hx).trans hi.le
  have hu := (slab_linear hK hB).uniform hD (f := fun _ => 0)
    (fun _ h => inward_strip hD hr hrd hK hB hT h)
  have he := (hu.deriv (.of_forall fun i => (hD i).differentiableOn)
    (strip_open _ _)).tendsto_at hw
  have hh (i) : deriv (G i) w = F i w := (hG i w).deriv
  simpa only [Function.comp_apply,hh,deriv_const'] using he

theorem real_interval_strip [l.NeBot] [l.IsCountablyGenerated]
    (hd : ∀ i, Differentiable ℂ (F i)) (hr : 0 < r) (hrd : r ≤ d) (hK : 0 ≤ K)
    (hb : ∀ᶠ i in l, ∀ z ∈ slab (-d) 0, ‖F i z‖ ≤ K)
    (ht : ∀ t : ℝ, |t-x| ≤ r → Tendsto (fun i => F i t) l (𝓝 0))
    (hw : w ∈ strip (-d) 0) : Tendsto (fun i => F i w) l (𝓝 0) := by
  let H := fun i (z : ℂ) => F i (z+x)
  have hv : w-(x:ℂ) ∈ strip (-d) 0 := by simpa [strip] using hw
  have h₁ : ∀ i, Differentiable ℂ (H i) := fun i => (hd i).comp (by fun_prop)
  have h₂ : ∀ᶠ i in l, ∀ z ∈ slab (-d) 0, ‖H i z‖ ≤ K :=
    hb.mono fun i hi z hz => hi _ (by simpa [slab] using hz)
  have h₃ (y : ℝ) (hy : |y| ≤ r) : Tendsto (fun i => H i y) l (𝓝 0) := by
    simpa [H] using ht (y+x) (by simpa using hy)
  simpa [H] using real_interval_center h₁ hr hrd hK h₂ h₃ hv

end Quench.Protocol
end
