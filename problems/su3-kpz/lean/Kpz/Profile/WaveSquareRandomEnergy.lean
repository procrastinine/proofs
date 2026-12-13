module

public import Kpz.Profile.WaveSquareRadians
public import Kpz.Profile.WaveSquareSampleCurve

/-!
# Integrating a random difference kernel

Parseval and Fubini express the mean squared Hilbert–Schmidt norm as
the integral of a scalar variance. Translating the second angle places
the diagonal at increment zero.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → Kernels}

lemma kernel_energy (hm : Measurable f) (hi : Integrable (fun ω => ‖f ω‖^2) μ) :
    (∫ ω, ‖Kernels.lift (f ω)‖^2 ∂μ) =
      ∫ x, ∫ y, ∫ ω, ‖f ω (x,y)‖^2 ∂μ ∂law ∂law := by
  let H (ω : Ω) (p : Point × Point) := ‖f ω p‖^2
  have he : Integrable (Function.uncurry H) (μ.prod (law.prod law)) := by
    have hc : Continuous (fun p : Kernels × (Point × Point) => p.1 p.2) := continuous_eval
    have hp : Measurable (Function.uncurry H) :=
      (hc.measurable.comp ((hm.comp measurable_fst).prodMk measurable_snd)).norm.pow_const 2
    apply (hi.comp_fst (law.prod law)).mono' hp.aestronglyMeasurable
    filter_upwards with p
    unfold Function.uncurry H
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((f p.1).norm_coe_le_norm _) 2
  have hj : Integrable (fun p => ∫ ω, H ω p ∂μ) (law.prod law) := he.integral_prod_right
  change _ = ∫ x, ∫ y, ∫ ω, H ω (x,y) ∂μ ∂law ∂law
  rw [← integral_prod _ hj,← integral_integral_swap he]
  exact integral_congr_ae (.of_forall fun ω => by
    dsimp only
    rw [Kernels.lift_norm,integral_prod (H ω) (((f ω).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))])

theorem translated_energy (hm : Measurable f) (hi : Integrable (fun ω => ‖f ω‖^2) μ) :
    (2*π)^2 * (∫ ω, ‖Kernels.lift (f ω)‖^2 ∂μ) =
      ∫ a in Ioc (-π) π, ∫ t in Ioc (-π) π, ∫ ω, ‖f ω (phase a,phase (a+t))‖^2 ∂μ := by
  have he (a : ℝ) :
      (∫ t in Ioc (-π) π, ∫ ω, ‖f ω (phase a,phase (a+t))‖^2 ∂μ) =
        2*π*(∫ y, ∫ ω, ‖f ω (phase a,y)‖^2 ∂μ ∂law) :=
    full_turn (fun y => ∫ ω, ‖f ω (phase a,y)‖^2 ∂μ) a
  simp_rw [he]
  rw [kernel_energy hm hi,integral_const_mul,turn (fun x => ∫ y, ∫ ω, ‖f ω (x,y)‖^2 ∂μ ∂law)]
  ring

end Kpz.Profile.UniformColour.Certificate.Square.Circle
