module

public import Mbl.Counting.Escape.RealLaw
public import Mbl.Counting.Escape.Gaussian
public import Mbl.Counting.Escape.ProjectionIntegral

/-!
# Positive transfer mass detects a set of invariant angles

Suppose the real characteristic function at each angle is the
autocorrelation of a unit vector in a strongly continuous unitary
group. Any positive upper limit of a fixed-range probability then
forces a positive Lebesgue measure of angles with positive memory.
Measurability in angle follows from the characteristic functions.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting.Escape

open MeasureTheory Filter Mbl.Limits
open scoped Topology InnerProductSpace

open ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : ℝ → Dynamics E} {x : E} {ν : ℝ → Measure ℝ} [∀ t, IsProbabilityMeasure (ν t)]

variable (hx : ‖x‖ = 1)
    (hc : ∀ t a, (charFun (ν t) a).re = (⟪x,(U a).U t x⟫_ℂ).re)

include hc

omit [CompleteSpace E] in
theorem measurable_auto (t : ℝ) : Measurable (fun a => (U a).autocorrelation x t) := by
  simp only [Dynamics.autocorrelation,← hc]
  exact (Complex.continuous_re.comp continuous_charFun).measurable

omit [CompleteSpace E] [∀ t, IsProbabilityMeasure (ν t)] in
theorem gaussian_auto (t : ℝ) :
    gaussianTest (ν t) = ∫ a, (U a).autocorrelation x t ∂gaussianReal 0 1 := by
  simp only [gaussianTest,Dynamics.autocorrelation,hc]

include hx

/-- The integrated projection formula for Gaussian transfer tests. -/
theorem gaussian_limit :
    Tendsto (triangular (fun t => gaussianTest (ν t))) atTop
      (𝓝 (∫ a, (U a).memory x ∂gaussianReal 0 1)) := by
  simp only [gaussian_auto hc]
  exact projection_integral hx (measurable_auto hc)

omit [CompleteSpace E] in
theorem gaussian_window {T : ℝ} (hT : 0 < T) (R : ℝ) :
    Real.exp (-(R^2)/2) * sampledReal ν T R ≤ triangular (fun t => gaussianTest (ν t)) T := by
  have hi : IntervalIntegrable (fun t => 2*(T-t)/T^2 * gaussianTest (ν t)) volume 0 T := by
    simp only [gaussian_auto hc]
    exact weighted_integrable hx (measurable_auto hc) hT
  unfold sampledReal triangular
  rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_of_le hT.le]
  refine integral_mono_of_nonneg ?_
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp hi) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hs := sub_nonneg.mpr ht.2
    change 0 ≤ Real.exp _ * (_ * _)
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) measureReal_nonneg)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [mul_left_comm]
    have hs := sub_nonneg.mpr ht.2
    exact mul_le_mul_of_nonneg_left (range_le_gaussian _ _) (by positivity)

/-- A quantitative lower bound on the integrated memory from any
fixed interval. -/
theorem range_le_memory (hν : Measurable ν) (R : ℝ) :
    Real.exp (-(R^2)/2) * limsup (fun T => sampledReal ν T R) atTop ≤
      ∫ a, (U a).memory x ∂gaussianReal 0 1 := by
  have ht := (gaussian_limit hx hc).div_const (Real.exp (-(R^2)/2))
  have hl : IsBoundedUnder (· ≥ ·) atTop (fun T => sampledReal ν T R) :=
    ⟨0,(eventually_gt_atTop (0:ℝ)).mono fun _ h =>
      (sampledReal_bound hν h (fun _ => measureReal_nonneg)).1⟩
  rw [mul_comm,← le_div_iff₀ (Real.exp_pos _)]
  refine (limsup_le_limsup ?_ hl.isCoboundedUnder_le ht.isBoundedUnder_le).trans_eq ht.limsup_eq
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact (le_div_iff₀' (Real.exp_pos _)).mpr (gaussian_window hx hc hT R)

omit hx hc in
/-- Positive integrated memory cannot be supported on a Lebesgue
null set. -/
theorem angles_of_integral (hp : 0 < ∫ a, (U a).memory x ∂gaussianReal 0 1) :
    0 < volume {a | 0 < (U a).memory x} := by
  by_contra! h
  have hz := (gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero)
    (le_antisymm h bot_le)
  have ha : ∀ᵐ a ∂gaussianReal 0 1, ¬ 0 < (U a).memory x := by
    rw [ae_iff]
    simpa only [not_not] using hz
  apply hp.ne'
  exact integral_eq_zero_of_ae (ha.mono fun a h =>
    le_antisymm (not_lt.mp h) (sq_nonneg _))

omit hx hc in
/-- The positive angle set follows from positive retained mass,
without assuming convergence for fixed intervals. -/
theorem positive_angles (hν : Measurable ν) (hx : ‖x‖ = 1)
    (hc : ∀ t a, (charFun (ν t) a).re = (⟪x,(U a).U t x⟫_ℂ).re)
    (hp : 0 < retained ν) : 0 < volume {a | 0 < (U a).memory x} := by
  obtain ⟨R,hR⟩ := (retained_pos_iff hν).mp hp
  exact angles_of_integral ((mul_pos (Real.exp_pos _) hR).trans_le
    (range_le_memory hx hc hν R))

end Mbl.Counting.Escape
