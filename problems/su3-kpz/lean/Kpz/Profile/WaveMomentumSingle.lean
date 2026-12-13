import Kpz.Profile.WaveUniformHeight

/-!
# Square integrability of spatial differences

The scale law and the cost of a single phase at unit length control
a sample of either sign. Differences between the spatial observable and
the difference quotient therefore have finite second moments.
-/

noncomputable section

open Real Set Filter Metric MeasureTheory
open scoped Topology ENNReal ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Clock

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {d : ℝ}

lemma one_sample (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hc : UnitCost D) (b t : ℝ) : MemLp (fun y => 1-phase (t*D.p b y)) 2 D.ν := by
  have hm' : Measurable (fun y => 1-phase (t*D.p b y)) := by
    unfold phase
    fun_prop
  rcases eq_or_ne t 0 with rfl|ht
  · simp [phase]
  apply (memLp_two_iff_integrable_sq_norm hm'.aestronglyMeasurable).mpr
  have hu := abs_pos.mpr ht
  have h₁ := Integrable.of_integral_ne_zero ((single hm hs hc b hu).trans_ne hu.ne')
  refine h₁.congr (.of_forall fun y => ?_)
  dsimp only
  rw [← show phase 0 = 1 by simp [phase],chord,chord]
  rcases abs_cases t with ⟨h,_⟩|⟨h,_⟩ <;> simp [h]

lemma shifted_memLp (hm : ∀ t, Measurable (D.p t)) (hs : ScaleLaw D)
    (hc : UnitCost D) (h x : ℝ) : MemLp (D.space x-D.shifted h) 2 D.ν := by
  have h₁ := one_sample hm hs hc 0 (x+1/h)
  have h₂ := one_sample hm hs hc h (1/h)
  have hm : Measurable (D.space x-D.shifted h) := by
    unfold Cut.space Cut.shifted Cut.slope phase
    fun_prop
  refine (h₂.sub h₁).congr_norm hm.aestronglyMeasurable (.of_forall fun y => ?_)
  simp only [Pi.sub_apply,sub_sub_sub_cancel_left,Cut.space,Cut.shifted,Cut.slope,
    Function.comp_apply]
  rw [phase_sub,phase_sub]
  congr 3
  ring

end Kpz.Profile.UniformColour.Certificate.Clock
