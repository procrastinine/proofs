module

public import Kpz.Profile.WaveAngleSegment

/-!
# Integration up to a smaller strip

The first derivative estimate has a simple pole at the boundary.
Its integral up to a fixed height grows only logarithmically.
-/

@[expose] public section
noncomputable section

open Filter Metric Set MeasureTheory Real
open scoped Topology ComplexConjugate

namespace Kpz.Profile.Cut.Angle

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → ℂ → ℂ} {c : ℂ} {B n t : ℝ}


lemma inv_integrable {T : ℝ} (hT₀ : 0 ≤ T) (hT : T < 1) (B : ℝ) :
    IntegrableOn (fun t => B/(1-t)) (Ioc 0 T) ∧
    (∫ t in Ioc 0 T, B/(1-t)) = B * (-log (1-T)) := by
  have hd (t : ℝ) (ht : t ∈ uIcc 0 T) :
      HasDerivAt (fun s => -(B * log (1-s))) (B/(1-t)) t := by
    rw [uIcc_of_le hT₀] at ht
    have hn : 1-t ≠ 0 := by linarith [ht.2]
    have h := (((((hasDerivAt_id' t).const_sub 1).log hn).const_mul B).neg)
    convert h using 1
    ring
  have hi : IntervalIntegrable (fun t => B/(1-t)) volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT₀]
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun t ht => by change 1-t ≠ 0; linarith [ht.2])
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT₀).mp hi,?_⟩
  rw [← intervalIntegral.integral_of_le hT₀,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp

omit [IsProbabilityMeasure μ] in
theorem integrate_variation [SFinite μ] {g : Ω → ℝ → ℝ} {v : Ω → ℝ} {T : ℝ}
    (hT₀ : 0 ≤ T) (hT : T < 1) (hm : Measurable (Function.uncurry g))
    (hv : Measurable v)
    (he : ∀ ω, (∫ t in Ioc 0 T, g ω t) = v ω)
    (hb : ∀ t ∈ Ioc 0 T, Integrable (fun ω => |g ω t|) μ ∧
      ∫ ω, |g ω t| ∂μ ≤ B/(1-t)) :
    Integrable v μ ∧ ∫ ω, |v ω| ∂μ ≤ B * (-log (1-T)) := by
  have hi := inv_integrable hT₀ hT B
  obtain ⟨_,ha,h⟩ := integral_bound_prod (μ := μ)
    (ν := volume.restrict (Ioc 0 T)) (f := fun ω t => |g ω t|)
    (continuous_abs.measurable.comp hm)
    (fun ω t => abs_nonneg _) ((ae_restrict_mem measurableSet_Ioc).mono hb) hi.1
  have hs (ω) : ‖v ω‖ ≤ ∫ t in Ioc 0 T, |g ω t| := by
    rw [← he]
    exact norm_integral_le_integral_norm _
  have hv' := ha.mono' hv.aestronglyMeasurable (.of_forall hs)
  refine ⟨hv',?_⟩
  simp only [← Real.norm_eq_abs]
  exact (integral_mono hv'.norm ha hs).trans (h.trans_eq hi.2)

end Kpz.Profile.Cut.Angle
