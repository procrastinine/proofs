module

public import Mbl.Counting.Escape.Angle
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# A single compact interval for all times within a sample

For each disorder sample, suppose one measurable function of angle
bounds all characteristic-function deficits. If its expectation tends
to zero at the origin, the laws are almost surely tight, uniformly over
time. Taking an outer measure bound avoids any measurability assumption
on the supremum over the time parameter.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting.Escape

open MeasureTheory Filter
open scoped Topology ENNReal

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Ω → ι → Measure ℝ} {d : Ω → ℝ → ℝ} {h : ℝ}

/-- A common bound on the characteristic-function deficits at every
time within each sample. -/
structure SampleBound (ν : Ω → ι → Measure ℝ) (d : Ω → ℝ → ℝ) : Prop where
  measurable : Measurable (Function.uncurry d)
  bound : ∀ ω a, 0 ≤ d ω a ∧ d ω a ≤ 2
  dominates : ∀ ω t a, 1 - (charFun (ν ω t) a).re ≤ d ω a

/-- Probability bound obtained by integrating the common deficit. -/
def envelope (d : Ω → ℝ → ℝ) (h : ℝ) (ω : Ω) :=
  h⁻¹ * ∫ a in -h..h, d ω a

namespace SampleBound

variable (hd : SampleBound ν d)
include hd

private theorem norm_le (ω : Ω) (a : ℝ) : ‖d ω a‖ ≤ 2 := by
  rw [Real.norm_of_nonneg (hd.bound ω a).1]
  exact (hd.bound ω a).2

private theorem integrable (h : ℝ) :
    Integrable (Function.uncurry d) (μ.prod (volume.restrict (Set.Ioc (-h) h))) :=
  Integrable.of_bound hd.measurable.aestronglyMeasurable 2
    (ae_of_all _ fun p => hd.norm_le p.1 p.2)

theorem envelope_nonneg (hh : 0 < h) (ω : Ω) : 0 ≤ envelope d h ω :=
  mul_nonneg (inv_nonneg.mpr hh.le)
    (intervalIntegral.integral_nonneg (by linarith) (fun a _ => (hd.bound ω a).1))

theorem envelope_integrable (hh : 0 < h) : Integrable (envelope d h) μ := by
  unfold envelope
  simp only [intervalIntegral.integral_of_le (show -h ≤ h by linarith)]
  exact (hd.integrable h).integral_prod_left.const_mul _

theorem envelope_integral (hh : 0 < h) :
    ∫ ω, envelope d h ω ∂μ = h⁻¹ * ∫ a in -h..h, ∫ ω, d ω a ∂μ := by
  simp only [envelope,intervalIntegral.integral_of_le (show -h ≤ h by linarith)]
  rw [integral_const_mul,integral_integral_swap (hd.integrable h)]

theorem envelope_small (hl : Tendsto (fun a => ∫ ω, d ω a ∂μ) (𝓝 0) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ h : ℝ, 0 < h ∧ (∫ ω, envelope d h ω ∂μ) < ε := by
  obtain ⟨r,hr,hf⟩ := Metric.eventually_nhds_iff.mp
    (hl.eventually_lt_const (show (0:ℝ) < ε/4 by positivity))
  let h := r/2
  have hh : 0 < h := half_pos hr
  have h₀ : -h ≤ h := by linarith
  have hi : IntervalIntegrable (fun a => ∫ ω, d ω a ∂μ) volume (-h) h :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h₀).mpr
      (hd.integrable h).integral_prod_right
  have ha := intervalIntegral.integral_mono_on h₀ hi (intervalIntegrable_const (c := ε/4))
    (fun a ha => (hf (y := a) (by rw [Real.dist_eq,sub_zero]
                                  exact (abs_le.mpr ha).trans_lt (half_lt_self hr))).le)
  rw [intervalIntegral.integral_const,smul_eq_mul] at ha
  refine ⟨h,hh,?_⟩
  rw [hd.envelope_integral hh,inv_mul_lt_iff₀ hh]
  nlinarith

variable [∀ ω t, IsProbabilityMeasure (ν ω t)]

/-- One bound controls every time, even for an uncountable family. -/
theorem tail (hh : 0 < h) (ω : Ω) (t : ι) :
    (ν ω t).real {x | 2/h < |x|} ≤ envelope d h ω := by
  refine (tail_le_angle (ν ω t) hh).trans (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on (by linarith)
      ((deficit_continuous _).intervalIntegrable _ _) ?_
      (fun a _ => hd.dominates ω t a)) (by positivity))
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
  exact Integrable.of_bound hd.measurable.of_uncurry_left.aestronglyMeasurable 2
    (ae_of_all _ (hd.norm_le ω))

/-- Markov's inequality bounds a bad sample set without assuming that
the supremum over times is measurable. -/
theorem bad_bound (hh : 0 < h) {δ : ℝ} (hδ : 0 < δ) :
    δ * μ.real {ω | ∃ t, δ ≤ (ν ω t).real {x | 2/h < |x|}} ≤
      ∫ ω, envelope d h ω ∂μ := by
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hδ.le)
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all μ (hd.envelope_nonneg hh))
      (hd.envelope_integrable hh) δ)
  rintro ω ⟨t,ht⟩
  exact ht.trans (hd.tail hh ω t)

theorem ae_range (hl : Tendsto (fun a => ∫ ω, d ω a ∂μ) (𝓝 0) (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂μ, ∃ R : ℝ, 0 < R ∧ ∀ t, (ν ω t).real {x | R < |x|} < δ := by
  rw [ae_iff,← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  by_contra! hb
  obtain ⟨h,hh,he⟩ := hd.envelope_small hl (mul_pos hδ hb)
  refine he.not_ge (le_trans (mul_le_mul_of_nonneg_left
    (measureReal_mono ?_) hδ.le) (hd.bad_bound hh hδ))
  intro ω hω
  exact hω _ (by positivity)

/-- Vanishing averaged deficit implies almost-sure tightness of the
entire family. The compact interval may depend on the sample. -/
theorem ae_tight (hl : Tendsto (fun a => ∫ ω, d ω a ∂μ) (𝓝 0) (𝓝 0)) :
    ∀ᵐ ω ∂μ, IsTightMeasureSet (Set.range (ν ω)) := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ =>
    hd.ae_range hl (show 0 < 1/((n:ℝ)+1) by positivity))] with ω hω
  refine tight_of_tail fun δ hδ => ?_
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  obtain ⟨R,hR,ht⟩ := hω n
  exact ⟨R,hR,fun t => (ht t).trans hn⟩

end SampleBound

end Mbl.Counting.Escape
