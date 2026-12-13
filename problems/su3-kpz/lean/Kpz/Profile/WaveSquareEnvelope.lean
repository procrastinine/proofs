module

public import Kpz.Profile.WaveSquareClip
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Random analytic curves

A pointwise moment bound on a circle controls the probability of a large
Lipschitz constant on the inner disk. The averaging integral allows the
same bound for dependent coordinates on arbitrary probability spaces.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Real Filter
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Square.Disk

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ω → ℂ → ℂ} {R r C : ℝ}

lemma envelope_integral (hr : 0 < R)
    (h : ∀ ω z, ‖z‖ ≤ R → DifferentiableAt ℂ (F ω) z)
    (hi : ∀ z, ‖z‖ ≤ R → Integrable (fun ω => ‖F ω z‖) μ)
    (hm : ∀ z, ‖z‖ ≤ R → Measurable (fun ω => F ω z))
    (hb : ∀ z, ‖z‖ ≤ R → (∫ ω, ‖F ω z‖ ∂μ) ≤ C) :
    Integrable (fun ω => envelope (F ω) R) μ ∧
      (∫ ω, envelope (F ω) R ∂μ) ≤ C := by
  let ν := volume.restrict (Ioc (0:ℝ) (2*π))
  let g := fun t : ℝ => fun ω => ‖F ω (circleMap 0 R t)‖
  have hc (t : ℝ) : ‖circleMap 0 R t‖ ≤ R := by simp [abs_of_pos hr]
  have hc' (ω : Ω) : Continuous (fun t => g t ω) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((h ω _ (hc t)).continuousAt.comp (continuous_circleMap 0 R).continuousAt).norm
  have hm' := (measurable_uncurry_of_continuous_of_measurable (u := g)
    hc' (fun t => (hm _ (hc t)).norm)).stronglyMeasurable
  have hg (t : ℝ) : (∫ ω, g t ω ∂μ) ≤ C := hb _ (hc t)
  have hgi : Integrable (Function.uncurry g) (ν.prod μ) := by
    refine (integrable_prod_iff hm'.aestronglyMeasurable).mpr
      ⟨ae_of_all _ (fun t => hi _ (hc t)),(integrable_const C).mono'
        hm'.norm.integral_prod_right'.aestronglyMeasurable ?_⟩
    filter_upwards with t
    change ‖∫ ω, ‖g t ω‖ ∂μ‖ ≤ C
    have hn (ω : Ω) : 0 ≤ g t ω := norm_nonneg _
    simp only [Real.norm_of_nonneg (hn _),
      Real.norm_of_nonneg (integral_nonneg hn)]
    exact hg t
  have he (ω : Ω) : envelope (F ω) R = (2*π)⁻¹ * ∫ t, g t ω ∂ν := by
    rw [envelope,circleAverage,intervalIntegral.integral_of_le two_pi_pos.le]
    rfl
  simp_rw [he]
  refine ⟨hgi.integral_prod_right.const_mul _,?_⟩
  rw [integral_const_mul,← integral_integral_swap hgi]
  refine (mul_le_mul_of_nonneg_left (integral_mono hgi.integral_prod_left
    (integrable_const C) hg) (by positivity : 0 ≤ (2*π)⁻¹)).trans ?_
  simp [ν,Real.volume_real_Ioc]
  field_simp
  rw [max_eq_left (by positivity : 0 ≤ π*2)]

lemma envelope_tail (hR : 1/2 ≤ R) (hr : 0 < r) {n : ℕ} (hn : min r n ≤ R/2)
    (h : ∀ ω z, ‖z‖ ≤ R → DifferentiableAt ℂ (F ω) z)
    (hi : ∀ z, ‖z‖ ≤ R → Integrable (fun ω => ‖F ω z‖) μ)
    (hm : ∀ z, ‖z‖ ≤ R → Measurable (fun ω => F ω z))
    (hb : ∀ z, ‖z‖ ≤ R → (∫ ω, ‖F ω z‖ ∂μ) ≤ C)
    {B : ℝ} (hB : 0 < B) :
    μ {ω | ¬Bound n (64*B) (F ω ∘ clip r)} ≤ ENNReal.ofReal (C/B) := by
  obtain ⟨he,hc⟩ := envelope_integral (by linarith : 0 < R) h hi hm hb
  have ht : {ω | ¬Bound n (64*B) (F ω ∘ clip r)} ⊆
      {ω | B ≤ envelope (F ω) R} := by
    intro ω hω
    change B ≤ envelope (F ω) R
    apply le_of_not_gt
    intro hh
    have hp := clipped hR hr hn (h ω)
    exact hω ⟨fun z hz => (hp.size z hz).trans (by linarith),
      fun z w hz hw => (hp.lip z w hz hw).trans
        (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)⟩
  refine (measure_mono ht).trans ?_
  have hq := (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun ω => envelope_pos (F ω) R)) he B).trans hc
  rw [mul_comm] at hq
  simpa [measureReal_def] using ENNReal.ofReal_le_ofReal ((le_div_iff₀ hB).mpr hq)

end Kpz.Profile.UniformColour.Certificate.Square.Disk
