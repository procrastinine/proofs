module

public import Mbl.Counting.Escape.Samples
public import Mbl.Counting.Escape.Detection
public import Mbl.Counting.Escape.Uniform
public import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Measurability and continuity of the averaged projection weights

For a family of unitary groups, measurability of each real
autocorrelation in the sample suffices to recover measurability
of the memory by a countable time limit. For transfer laws the
characteristic functions also supply the angle dependence.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting.Escape

open MeasureTheory Filter Mbl.Limits
open scoped Topology InnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {D : Ω → Dynamics E} {x : E}

theorem projection_limit (U : Dynamics E) (x : E) :
    Tendsto (triangular (U.autocorrelation x)) atTop (𝓝 (U.memory x)) := by
  have h : Tendsto (fun T : ℝ => U.mean 0 T x) atTop (𝓝 (U.conserved x)) :=
    U.mean_ergodic (a := fun _ => 0) (b := id) (by simp only [sub_zero]; exact tendsto_id) x
  exact (h.norm.pow 2).congr' (Eventually.of_forall fun T =>
    (Block.triangular_mean U x T).symm)

/-- The memory weights are measurable without imposing any
measurable structure on the space of unitary groups. -/
theorem measurable_memory (hm : ∀ t, Measurable (fun a => (D a).autocorrelation x t)) :
    Measurable (fun a => (D a).memory x) := by
  refine measurable_of_tendsto_metrizable
    (f := fun n ω => triangular ((D ω).autocorrelation x) n) ?_
    (tendsto_pi_nhds.mpr (fun ω => (projection_limit (D ω) x).comp tendsto_natCast_atTop_atTop))
  intro n
  simp only [triangular,intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
  have h : Measurable (Function.uncurry fun t ω =>
      2*((n:ℝ)-t)/n^2 * (D ω).autocorrelation x t) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => (show Continuous (fun t : ℝ => 2*((n:ℝ)-t)/n^2) by fun_prop).mul
        ((D ω).continuous_autocorrelation x)) (fun t => measurable_const.mul (hm t))
  exact h.stronglyMeasurable.integral_prod_left.measurable

theorem normalized_memory (U : Dynamics E) (hx : ‖x‖ = 1) :
    0 ≤ U.memory x ∧ U.memory x ≤ 1 :=
  ⟨sq_nonneg _,pow_le_one₀ (norm_nonneg _) ((U.norm_conserved x).trans_eq hx)⟩

theorem memory_integrable (hx : ‖x‖ = 1)
    (hm : ∀ t, Measurable (fun a => (D a).autocorrelation x t)) :
    Integrable (fun a => (D a).memory x) μ := by
  refine Integrable.of_bound (measurable_memory hm).aestronglyMeasurable 1
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (normalized_memory _ hx).1]
  exact (normalized_memory _ hx).2

/-- An all-time lower bound for the real coefficient after averaging
over disorder gives the same lower bound for the averaged projection. -/
theorem le_memory_integral (hx : ‖x‖ = 1)
    (hm : ∀ t, Measurable (fun a => (D a).autocorrelation x t))
    {b : ℝ} (hb : ∀ t, b ≤ ∫ a, (D a).autocorrelation x t ∂μ) :
    b ≤ ∫ a, (D a).memory x ∂μ := by
  apply ge_of_tendsto (projection_integral hx hm)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  rw [← Block.triangular_constant ht b]
  exact intervalIntegral.integral_mono_on ht.le
    ((show Continuous (fun t : ℝ => 2*(T-t)/T^2 * b) by fun_prop).intervalIntegrable _ _)
    (weighted_integrable hx hm ht) (fun t h => mul_le_mul_of_nonneg_left (hb t)
      (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h.2)) (sq_nonneg _)))

theorem measurable_charFun_sample {ν : Ω → Measure ℝ} (hν : Measurable ν) (a : ℝ) :
    Measurable (fun ω => (charFun (ν ω) a).re) := by
  let κ : ProbabilityTheory.Kernel Ω ℝ := ⟨ν,hν⟩
  have he : Continuous (fun x : ℝ => Complex.exp (↑a * ↑x * Complex.I)) := by fun_prop
  simp only [charFun_apply_real]
  exact Complex.continuous_re.measurable.comp
    (he.stronglyMeasurable.integral_kernel (κ := κ)).measurable

variable {U : Ω → ℝ → Dynamics E} {ν : Ω → ℝ → Measure ℝ}
    [∀ ω t, IsProbabilityMeasure (ν ω t)]
    (hν : ∀ t, Measurable (fun ω => ν ω t))
    (hc : ∀ ω t a, (charFun (ν ω t) a).re = (⟪x,(U ω a).U t x⟫_ℂ).re)

include hν hc

omit [CompleteSpace E] [∀ ω t, IsProbabilityMeasure (ν ω t)] in
theorem measurable_sample (a t : ℝ) :
    Measurable (fun ω => (U ω a).autocorrelation x t) := by
  simp only [Dynamics.autocorrelation,← hc]
  exact measurable_charFun_sample (hν t) a

omit [CompleteSpace E] in
theorem measurable_pair (t : ℝ) :
    Measurable (fun p : Ω × ℝ => (U p.1 p.2).autocorrelation x t) := by
  have hm : Measurable (Function.uncurry (fun a ω => (U ω a).autocorrelation x t)) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => by
      simp only [Dynamics.autocorrelation,← hc]
      exact Complex.continuous_re.comp continuous_charFun)
      (fun a => measurable_sample hν hc a t)
  exact hm.comp measurable_swap

/-- The common deficit in a sample is twice the weight outside the
invariant subspace at that angle. -/
theorem projection_bound (hx : ‖x‖ = 1) :
    SampleBound ν (fun ω a => 2*(1-(U ω a).memory x)) where
  measurable := measurable_const.mul (measurable_const.sub
    (measurable_memory (D := fun p : Ω × ℝ => U p.1 p.2) (measurable_pair hν hc)))
  bound ω a := by
    obtain ⟨h,h'⟩ := normalized_memory (U ω a) hx
    constructor <;> linarith
  dominates ω t a := by
    rw [hc]
    have h := time_lower (U ω a) x t
    rw [hx] at h
    linarith

end Mbl.Counting.Escape
