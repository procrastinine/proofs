module

public import Kpz.Profile.WaveAngleSegment

/-!
# A strip estimate for the derivative of a lifted argument

On a disk about a given point the distance to the strip boundary
decreases by at most a factor two. A weighted logarithmic bound on
that circle therefore gives a derivative estimate uniform on each
smaller strip.
-/

@[expose] public section
noncomputable section

open Filter Metric Set MeasureTheory Real
open scoped Topology ComplexConjugate

namespace Kpz.Profile.Cut.Angle

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → ℂ → ℂ} {c : ℂ} {B n t : ℝ}


def EnergyBound (μ : Measure Ω) (f : Ω → ℂ → ℂ) (n B : ℝ) : Prop :=
  ∀ z ∈ strip,
    Integrable (fun ω => energy (f ω z) (f ω (conj z))) μ ∧
    ∫ ω, energy (f ω z) (f ω (conj z)) ∂μ ≤ B * (n + |z.re|)^2 / (1-2*|z.im|)

def radius (t : ℝ) := (1-t)/4

lemma radius_pos (ht : t < 1) : 0 < radius t := by unfold radius; linarith

lemma disk_strip (hc : |c.im| ≤ t/2) (ht : t < 1) :
    closedBall c (radius t) ⊆ strip := by
  intro z hz
  have h := (Complex.abs_im_le_norm (z-c)).trans (mem_closedBall_iff_norm.mp hz)
  rw [Complex.sub_im,radius] at h
  show |z.im| < 1/2
  linarith [abs_sub_abs_le_abs_sub z.im c.im]

lemma disk_width (hn : 1 ≤ n) (hc : |c.im| ≤ t/2) {z : ℂ} (hz : z ∈ closedBall c (radius t)) :
    n + |z.re| ≤ 2 * (n + |c.re|) ∧ (1-t)/2 ≤ 1-2*|z.im| := by
  have hi := (Complex.abs_im_le_norm (z-c)).trans (mem_closedBall_iff_norm.mp hz)
  have hr := (Complex.abs_re_le_norm (z-c)).trans (mem_closedBall_iff_norm.mp hz)
  rw [Complex.sub_im,radius] at hi
  rw [Complex.sub_re,radius] at hr
  constructor
  · linarith [abs_sub_abs_le_abs_sub z.re c.re,abs_nonneg c.re,abs_nonneg c.im]
  · linarith [abs_sub_abs_le_abs_sub z.im c.im]

omit [IsProbabilityMeasure μ] in
theorem disk_energy (he : EnergyBound μ f n B) (hn : 1 ≤ n) (hB : 0 ≤ B)
    (hc : |c.im| ≤ t/2) (ht : t < 1) {z : ℂ} (hz : z ∈ closedBall c (radius t)) :
    Integrable (fun ω => energy (f ω z) (f ω (conj z))) μ ∧
    ∫ ω, energy (f ω z) (f ω (conj z)) ∂μ ≤ 8*B * (n + |c.re|)^2 / (1-t) := by
  obtain ⟨hi,h⟩ := he z (disk_strip hc ht hz)
  obtain ⟨hw,hδ⟩ := disk_width hn hc hz
  have hn' : 0 < n := by linarith
  refine ⟨hi,h.trans ?_⟩
  calc
    _ ≤ B * (2 * (n + |c.re|))^2 / ((1-t)/2) := by
      have : 0 < (1-t)/2 := by linarith
      gcongr
    _ = _ := by rw [div_div_eq_mul_div]; ring

attribute [local irreducible] stripPhase

lemma lift_measurable (hm : Measurable (Function.uncurry f)) :
    Measurable (fun p : Ω × ℂ => stripPhase (f p.1) p.2) := by
  have h : Measurable (fun p : ℂ × Ω => f p.2 p.1) := hm.comp measurable_swap
  exact (measurable_stripPhase h).comp measurable_swap

theorem weighted_derivative (hf : ∀ ω, PhasePath (f ω)) (hm : Measurable (Function.uncurry f))
    (he : EnergyBound μ f n B) (hn : 1 ≤ n) (hB : 0 ≤ B)
    (hc : |c.im| ≤ t/2) (ht : t < 1)
    {p : Ω → ℝ} {K L : ℝ} (hL : 1 ≤ L) (hp : Measurable p)
    (hp₀ : ∀ ω, 0 ≤ p ω) (hp₂ : ∀ ω, p ω ≤ 2) (hk : ∫ ω, p ω ∂μ ≤ K) :
    Integrable (fun ω => p ω * ‖deriv (stripPhase (f ω)) c‖) μ ∧
    ∫ ω, p ω * ‖deriv (stripPhase (f ω)) c‖ ∂μ ≤
      (2/radius t) * ((log L + 2)*K + (2/L) * (8*B * (n + |c.re|)^2 / (1-t))) := by
  have hm' : Measurable (Function.uncurry fun ω => stripPhase (f ω)) := lift_measurable hm
  have ha (ω) := (hf ω).lift
  have hc' := disk_strip hc ht (mem_closedBall_self (radius_pos ht).le)
  have hp' : Integrable p μ := (integrable_const (2:ℝ)).mono' hp.aestronglyMeasurable
    (.of_forall fun ω => (Real.norm_of_nonneg (hp₀ ω)).trans_le (hp₂ ω))
  refine weighted_gradient (f := fun ω => stripPhase (f ω)) (radius_pos ht)
    (fun ω => (ha ω).mono (disk_strip hc ht)) hm' (measurable_derivative hm' ha hc') hp hp₀ ?_
  intro z hz
  have hz' := sphere_subset_closedBall hz
  have hs := disk_strip hc ht hz'
  have h := disk_energy he hn hB hc ht hz'
  exact weighted_im (z := fun ω => stripPhase (f ω) z) hL
    (hm'.comp measurable_prodMk_right) hp' hp₀ hp₂ hk
    (fun ω => (hf ω).exponential z hs) (fun ω => (hf ω).reflection z hs) h.1 h.2

end Kpz.Profile.Cut.Angle
