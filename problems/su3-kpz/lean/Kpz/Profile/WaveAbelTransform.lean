module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A change of variable for binomial moments

Replacing a unitary by its average with the identity multiplies the
argument of its resolvent by a fractional linear map. We work with
the corresponding scalar functions on the spectrum and first prove
the identity near zero, where both geometric series converge.
-/
@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Metric Set
open scoped Topology ComplexConjugate

namespace Kpz.Profile.Cut.Abel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {a : X → ℝ} {g : X → ℂ} {z : ℂ} {ρ B : ℝ}

def series (b : ℕ → ℂ) (z : ℂ) : ℂ := ∑' n : ℕ, z^n * b n

def moments (μ : Measure X) (a : X → ℝ) (g : X → ℂ) (n : ℕ) : ℂ :=
  ∫ x, (g x)^n * (a x:ℂ) ∂μ

def transform (μ : Measure X) (a : X → ℝ) (g : X → ℂ) (z : ℂ) : ℂ :=
  ∫ x, (1-z*g x)⁻¹ * (a x:ℂ) ∂μ

def mean (g : X → ℂ) (x : X) : ℂ := (1+g x)/2

def ratio (z : ℂ) : ℂ := 2*z/(1+z)

omit [MeasurableSpace X] in
lemma mean_bound (hg : ∀ x, ‖g x‖ ≤ 1) (x : X) : ‖mean g x‖ ≤ 1 := by
  rw [mean,norm_div,Complex.norm_ofNat]
  have h := norm_add_le (1:ℂ) (g x)
  rw [norm_one] at h
  linarith [hg x]

lemma moment_bound (ha : Integrable a μ) (hg : ∀ x, ‖g x‖ ≤ 1) (n : ℕ) :
    ‖moments μ a g n‖ ≤ ∫ x, ‖a x‖ ∂μ := by
  refine norm_integral_le_of_norm_le ha.norm (ae_of_all _ fun x => ?_)
  rw [norm_mul,norm_pow,norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hg x))

lemma transform_eq (ha : Integrable a μ) (hm : Measurable g) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hz : ‖z‖ < 1) : transform μ a g z = series (moments μ a g) z := by
  let f (n : ℕ) (x : X) := z^n * ((g x)^n * (a x:ℂ))
  have hb (n : ℕ) (x : X) : ‖f n x‖ ≤ ‖z‖^n * ‖a x‖ := by
    unfold f
    rw [norm_mul,norm_pow,norm_mul,norm_pow,norm_real]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hg x)))
      (by positivity)
  have hi (n : ℕ) : Integrable (f n) μ :=
    (ha.norm.const_mul (‖z‖^n)).mono'
      (((hm.pow_const n).aestronglyMeasurable.mul
        (ha.ofReal (𝕜 := ℂ)).aestronglyMeasurable).const_mul _) (ae_of_all _ (hb n))
  have hs : Summable (fun n => ∫ x, ‖f n x‖ ∂μ) := by
    refine ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_right
      (∫ x, ‖a x‖ ∂μ)).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    intro n
    rw [← integral_const_mul]
    exact integral_mono (hi n).norm (ha.norm.const_mul _) (hb n)
  have he (x : X) : (∑' n, f n x) = (1-z*g x)⁻¹ * (a x:ℂ) := by
    have h : ‖z*g x‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg z) (hg x)).trans_lt hz
    exact (((hasSum_geometric_of_norm_lt_one h).mul_right (a x:ℂ)).congr_fun
      (fun n => by simp only [f,mul_pow,mul_assoc])).tsum_eq
  unfold transform series moments
  simp_rw [← he]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  exact tsum_congr fun n => integral_const_mul _ _

lemma series_analytic {b : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hb : ∀ n, ‖b n‖ ≤ B / R^n) (hz : ‖z‖ < R) : AnalyticAt ℂ (series b) z := by
  obtain ⟨r,hr,hr'⟩ := exists_between hz
  have hs := (summable_geometric_of_lt_one (div_nonneg ((norm_nonneg _).trans hr.le) hR.le)
    ((div_lt_one hR).mpr hr')).mul_right B
  have hd : DifferentiableOn ℂ (series b) (ball 0 r) := by
    apply differentiableOn_tsum_of_summable_norm hs (F := fun n w => w^n * b n)
      (fun _ => by fun_prop) isOpen_ball
    intro n w hw
    rw [mem_ball_zero_iff] at hw
    rw [norm_mul,norm_pow,div_pow,div_mul_eq_mul_div,mul_div_assoc]
    have hr0 := (norm_nonneg _).trans hr.le
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw.le n) (hb n)
      (norm_nonneg _) (by positivity)
  exact hd.analyticOnNhd isOpen_ball _ (mem_ball_zero_iff.mpr hr)

lemma transform_mean (μ : Measure X) (a : X → ℝ) (g : X → ℂ)
    (hz : 1 + z ≠ 0) :
    transform μ a g z = (1+z)⁻¹ * transform μ a (mean g) (ratio z) := by
  unfold transform
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← mul_assoc,← mul_inv]
  have he : (1+z) * (1-ratio z * mean g x) = 1-z*g x := by
    unfold ratio mean
    field_simp
    ring
  rw [he]

lemma ratio_analytic (hz : 1 + z ≠ 0) : AnalyticAt ℂ ratio z :=
  (analyticAt_const.mul analyticAt_id).div (analyticAt_const.add analyticAt_id) hz

theorem transform_series {R : ℝ} (hR : 0 < R)
    (ha : Integrable a μ) (hm : Measurable g) (hg : ∀ x, ‖g x‖ ≤ 1)
    (hb : ∀ n, ‖moments μ a (mean g) n‖ ≤ B / R^n)
    {U : Set ℂ} (hc : IsPreconnected U) (h₀ : 0 ∈ U)
    (hU : ∀ w ∈ U, ‖w‖ < 1 ∧ 1+w ≠ 0 ∧ ‖ratio w‖ < R) (hz : z ∈ U) :
    transform μ a g z = (1+z)⁻¹ * series (moments μ a (mean g)) (ratio z) := by
  have h₁ : AnalyticOnNhd ℂ (series (moments μ a g)) U := by
    intro w hw
    refine series_analytic zero_lt_one (B := ∫ x, ‖a x‖ ∂μ) (fun n => ?_) (hU _ hw).1
    simpa using moment_bound ha hg n
  have h₂ : AnalyticOnNhd ℂ
      (fun w => (1+w)⁻¹ * series (moments μ a (mean g)) (ratio w)) U := by
    intro w hw
    obtain ⟨_,hn,hr⟩ := hU _ hw
    exact ((analyticAt_const.add analyticAt_id).inv hn).mul
      ((series_analytic hR hb hr).comp (ratio_analytic hn))
  rw [transform_eq ha hm hg (hU _ hz).1]
  refine h₁.eqOn_of_preconnected_of_eventuallyEq h₂ hc h₀ ?_ hz
  have ht : ∀ᶠ w in 𝓝 (0:ℂ), ‖ratio w‖ < 1 :=
    (ratio_analytic (by simp : (1:ℂ)+0 ≠ 0)).continuousAt.norm.eventually
      (gt_mem_nhds (by simp [ratio]))
  filter_upwards [ht,ball_mem_nhds (0:ℂ) zero_lt_one,
    (continuousAt_const.add continuousAt_id).eventually_ne (by simp : (1:ℂ)+0 ≠ 0)] with w hw hh hn
  change 1+w ≠ 0 at hn
  rw [← transform_eq ha hm hg (mem_ball_zero_iff.mp hh),transform_mean μ a g hn,
    transform_eq ha (by unfold mean; fun_prop) (mean_bound hg) hw]

end Kpz.Profile.Cut.Abel
