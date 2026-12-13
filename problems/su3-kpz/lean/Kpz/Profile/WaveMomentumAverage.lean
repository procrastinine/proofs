module

public import Kpz.Profile.WaveMomentumGreenLaw

/-!
# Averaging the fixed-list norm identity

A static row calculation gives a squared distance for each realized
list. Integrating that distance in the opposite order leaves only the
characteristic function of the list at each point of the cut. The
argument permits an infinite measure on the cut.
-/

@[expose] public section

noncomputable section

open Real Filter Set MeasureTheory
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Clock.Data

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Ω} [SFinite ν]

/-- Both the integrability of the averaged cost and its value follow
from the fixed-list isometry and the one-point characteristic function. -/
theorem average_lists {F : X → Ω → ℂ} {J : X → ℝ} {a p w : Ω → ℝ}
    (hm : Measurable (Function.uncurry F)) (hu : ∀ s y, ‖F s y‖ = 1)
    (hj : Integrable J μ)
    (hc : ∀ᵐ s ∂μ, Integrable (fun y => ‖1-F s y‖^2) ν ∧
      (∫ y, ‖1-F s y‖^2 ∂ν) = 2*J s)
    (hgen : ∀ y, (∫ s, (F s y).re ∂μ) = exp (-a y)*cos (p y - w y)) :
    Integrable (fun y => damped (a y) (p y) (w y)) ν ∧
      (∫ y, damped (a y) (p y) (w y) ∂ν) = 2*(∫ s, J s ∂μ) := by
  let f (s : X) (y : Ω) := ‖1-F s y‖^2
  have he (y : Ω) : (∫ s, f s y ∂μ) = damped (a y) (p y) (w y) := by
    have hi : Integrable (fun s => F s y) μ :=
      (integrable_const (1:ℝ)).mono' (hm.comp measurable_prodMk_right).aestronglyMeasurable
        (.of_forall fun s => (hu s y).le)
    have hs (s : X) : f s y = 2*(1-(F s y).re) := by
      unfold f
      rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,Complex.normSq_eq_norm_sq,
        hu,one_mul,Complex.conj_re]
      ring
    have hreal : Integrable (fun s => (F s y).re) μ := hi.re
    simp_rw [hs]
    rw [integral_const_mul,integral_sub (integrable_const _) hreal,
      integral_const,probReal_univ,one_smul,hgen,damped]
  have hf : Integrable (Function.uncurry f) (μ.prod ν) := by
    have hfm : Measurable (Function.uncurry f) := (measurable_const.sub hm).norm.pow_const 2
    apply (integrable_prod_iff hfm.aestronglyMeasurable).mpr
    refine ⟨hc.mono (fun _ hs => hs.1),(hj.const_mul 2).congr ?_⟩
    filter_upwards [hc] with s hs
    simp only [Function.uncurry,f,Real.norm_of_nonneg (sq_nonneg _),hs.2]
  simp_rw [← he]
  refine ⟨hf.integral_prod_right,?_⟩
  rw [← integral_integral_swap hf, ← integral_const_mul]
  exact integral_congr_ae (hc.mono fun _ hs => hs.2)

end Kpz.Profile.UniformColour.Certificate.Clock.Data
