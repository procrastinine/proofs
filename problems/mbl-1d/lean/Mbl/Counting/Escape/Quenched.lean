module

public import Mbl.Counting.Escape.SampleProjection
public import Mbl.Counting.Escape.SlidingReal
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Passing from disorder-averaged characteristics to sample statements

Suppose each sample has a realization by unitary groups for the real
parts of its transfer characteristics. Averaged continuity at zero
already gives almost-sure tightness. When the averaged characteristics
also have a unitary realization, vanishing projection weight gives
almost-sure escape on every translated time window.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting.Escape

open MeasureTheory Filter Mbl.Limits
open scoped Topology InnerProductSpace

open ProbabilityTheory

section Samples

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {U : ℝ → Dynamics E} {x : E} {D : Ω → ℝ → Dynamics F} {y : F}
    {ν : Ω → ℝ → Measure ℝ} [∀ ω t, IsProbabilityMeasure (ν ω t)]
    {ρ : ℝ → Measure ℝ}

variable (hν : ∀ t, Measurable (fun ω => ν ω t))
    (hy : ‖y‖ = 1)
    (hc : ∀ ω t a, (charFun (ν ω t) a).re = (⟪y,(D ω a).U t y⟫_ℂ).re)
    (ha : ∀ t a, (charFun (ρ t) a).re = ∫ ω, (charFun (ν ω t) a).re ∂μ)
include hν hy hc ha

omit hν hy [IsProbabilityMeasure μ] [CompleteSpace F] [∀ ω t, IsProbabilityMeasure (ν ω t)] in
private theorem averaged (t a : ℝ) :
    (charFun (ρ t) a).re = ∫ ω, (D ω a).autocorrelation y t ∂μ := by
  simp only [ha,hc,Dynamics.autocorrelation]

omit [∀ ω t, IsProbabilityMeasure (ν ω t)] in
theorem projection_continuity (h : AngleContinuous ρ) :
    Tendsto (fun a => ∫ ω, 2*(1-(D ω a).memory y) ∂μ) (𝓝 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h (ε/4) (by positivity)] with a hb
  have hi := memory_integrable (μ := μ) hy (measurable_sample hν hc a)
  have hm : 1-ε/4 ≤ ∫ ω, (D ω a).memory y ∂μ := by
    refine le_memory_integral hy (measurable_sample hν hc a) (fun t => ?_)
    rw [← averaged hc ha]
    linarith [hb t]
  have hz : 0 ≤ ∫ ω, 2*(1-(D ω a).memory y) ∂μ :=
    integral_nonneg fun ω => mul_nonneg (by norm_num)
      (sub_nonneg.mpr (normalized_memory _ hy).2)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hz,integral_const_mul,
    integral_sub (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  linarith

/-- The fixed interval needed to control all times can depend on the
sample. No spatial ergodicity for individual samples is assumed. -/
theorem ae_tight_of_angle (h : AngleContinuous ρ) :
    ∀ᵐ ω ∂μ, IsTightMeasureSet (Set.range (ν ω)) :=
  (projection_bound hν hc hy).ae_tight (projection_continuity hν hy hc ha h)

variable (hρ : ∀ t a, (charFun (ρ t) a).re = (⟪x,(U a).U t x⟫_ℂ).re)
include hρ

omit [∀ ω t, IsProbabilityMeasure (ν ω t)] in
/-- The annealed invariant projection has precisely the expected
squared norm of the sample invariant projections. -/
theorem memory_average (a : ℝ) :
    (U a).memory x = ∫ ω, (D ω a).memory y ∂μ := by
  have he : (U a).autocorrelation x = fun t => ∫ ω, (D ω a).autocorrelation y t ∂μ := by
    ext t
    exact (hρ t a).symm.trans (averaged hc ha t a)
  have ht := projection_limit (U a) x
  rw [he] at ht
  exact tendsto_nhds_unique ht (projection_integral hy (measurable_sample hν hc a))

theorem gaussian_average :
    (∫ a, (U a).memory x ∂gaussianReal 0 1) =
      ∫ ω, ∫ a, (D ω a).memory y ∂gaussianReal 0 1 ∂μ := by
  have hi : Integrable (Function.uncurry (fun ω a => (D ω a).memory y))
      (μ.prod (gaussianReal 0 1)) :=
    memory_integrable (D := fun p : Ω × ℝ => D p.1 p.2) hy (measurable_pair hν hc)
  simp_rw [memory_average hν hy hc ha hρ]
  exact (integral_integral_swap hi).symm

/-- Vanishing weight in disorder mean forces escape, simultaneously
for all finite ranges and starting times, in almost every sample. -/
theorem ae_slides_of_integral (hz : (∫ a, (U a).memory x ∂gaussianReal 0 1) = 0) :
    ∀ᵐ ω ∂μ, SlidesOut (ν ω) := by
  have hi : Integrable (Function.uncurry (fun ω a => (D ω a).memory y))
      (μ.prod (gaussianReal 0 1)) :=
    memory_integrable (D := fun p : Ω × ℝ => D p.1 p.2) hy (measurable_pair hν hc)
  rw [gaussian_average hν hy hc ha hρ] at hz
  have hp : 0 ≤ (fun ω => ∫ a, (D ω a).memory y ∂gaussianReal 0 1) :=
    fun ω => integral_nonneg fun a => (normalized_memory _ hy).1
  exact ((integral_eq_zero_iff_of_nonneg hp hi.integral_prod_left).mp hz).mono
    fun ω hω => slides_of_integral hy (hc ω) hω

variable [∀ t, IsProbabilityMeasure (ρ t)]

/-- The alternatives hold simultaneously for the averaged law and
almost surely for the sample laws. Only the averaged realization
needs the implication from a positive set of invariant angles to
uniform continuity at zero. -/
theorem quenched_dichotomy (hm : Measurable ρ) (hx : ‖x‖ = 1)
    (h : 0 < volume {a | 0 < (U a).memory x} → AngleContinuous ρ) :
    (retained ρ = 0 ∧ SlidesOut ρ ∧ ∀ᵐ ω ∂μ, SlidesOut (ν ω)) ∨
    (retained ρ = 1 ∧ IsTightMeasureSet (Set.range ρ) ∧
      ∀ᵐ ω ∂μ, IsTightMeasureSet (Set.range (ν ω))) := by
  by_cases hp : 0 < volume {a | 0 < (U a).memory x}
  · exact Or.inr ⟨retained_of_angle hm (h hp),tight_of_angle (h hp),
      ae_tight_of_angle hν hy hc ha (h hp)⟩
  have hz : (∫ a, (U a).memory x ∂gaussianReal 0 1) = 0 :=
    le_antisymm (le_of_not_gt fun hpos => hp (angles_of_integral hpos))
      (integral_nonneg fun _ => sq_nonneg _)
  have hm₀ := le_of_not_gt (fun hpos => hp (positive_angles hm hx hρ hpos))
  exact Or.inl ⟨le_antisymm hm₀ (retained_nonneg hm),slides_of_integral hx hρ hz,
    ae_slides_of_integral hν hy hc ha hρ hz⟩

end Samples

section Mixture

variable {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Ω → ℝ → Measure ℝ} [∀ ω t, IsProbabilityMeasure (ν ω t)]
    {ρ : ℝ → Measure ℝ} (hν : Measurable (Function.uncurry ν))
    (he : ∀ t, ρ t = μ.bind (fun ω => ν ω t))

include hν he

theorem probability_mixture (t : ℝ) : IsProbabilityMeasure (ρ t) := by
  constructor
  rw [he,Measure.bind_apply MeasurableSet.univ hν.of_uncurry_right.aemeasurable]
  simp

omit [∀ ω t, IsProbabilityMeasure (ν ω t)] in
theorem measurable_mixture : Measurable ρ := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  have h (t : ℝ) : ρ t S = ∫⁻ ω, ν ω t S ∂μ := by
    rw [he,Measure.bind_apply hS hν.of_uncurry_right.aemeasurable]
  simp only [h]
  exact Measurable.lintegral_prod_left (f := fun ω t => ν ω t S)
    ((Measure.measurable_coe hS).comp hν)

/-- Averaging the laws themselves gives the required identity
for the real characteristics. -/
theorem charFun_mixture (t a : ℝ) :
    (charFun (ρ t) a).re = ∫ ω, (charFun (ν ω t) a).re ∂μ := by
  let := probability_mixture hν he t
  let κ : Kernel Ω ℝ := ⟨fun ω => ν ω t,hν.of_uncurry_right⟩
  have hk : ρ t = (κ ∘ₖ Kernel.const Unit μ) () :=
    (he t).trans (Measure.comp_eq_comp_const_apply (κ := κ))
  have hi : Integrable (fun z => Real.cos (a*z)) (ρ t) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z => ?_)
    exact (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one _)
  simp only [re_charFun]
  rw [hk] at hi ⊢
  exact Kernel.integral_comp hi

variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {U : ℝ → Dynamics E} {x : E} {D : Ω → ℝ → Dynamics F} {y : F}

/-- A formulation for a jointly measurable sample law and its
actual mixture. No separate assumptions on measurability of the
averaged law or on the averaging of projection weights are needed. -/
theorem mixture_dichotomy (hy : ‖y‖ = 1)
    (hc : ∀ ω t a, (charFun (ν ω t) a).re = (⟪y,(D ω a).U t y⟫_ℂ).re)
    (hρ : ∀ t a, (charFun (ρ t) a).re = (⟪x,(U a).U t x⟫_ℂ).re)
    (hx : ‖x‖ = 1)
    (h : 0 < volume {a | 0 < (U a).memory x} → AngleContinuous ρ) :
    (retained ρ = 0 ∧ SlidesOut ρ ∧ ∀ᵐ ω ∂μ, SlidesOut (ν ω)) ∨
    (retained ρ = 1 ∧ IsTightMeasureSet (Set.range ρ) ∧
      ∀ᵐ ω ∂μ, IsTightMeasureSet (Set.range (ν ω))) := by
  let := probability_mixture hν he
  exact quenched_dichotomy (fun _ => hν.of_uncurry_right) hy hc
    (charFun_mixture hν he) hρ (measurable_mixture hν he) hx h

end Mixture

end Mbl.Counting.Escape
