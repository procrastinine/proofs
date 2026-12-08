import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Moment inequalities for a probability measure on the line

Elementary inequalities used in the proof of thm:transfer-moments (ii), (iii):

* `lyapunov_abs_rpow`: `E|X|^r ≤ (E|X|^s)^{r/s}` for `0 < r ≤ s` (Jensen);
* `integral_mul_sq_le`: the Cauchy--Schwarz inequality `(E fg)² ≤ E f² · E g²`;
* `window_second_moment`: `E[X²; a < |X| < b] ≥ E X² - a² - E X⁴ / b²`;
* `window_prob_lower`: `E[X²; W]² ≤ E X⁴ · P(W)`.
-/
noncomputable section
open MeasureTheory Set
namespace Kpz.Experiment

lemma abs_rpow_two (x : ℝ) : |x| ^ (2 : ℝ) = x ^ 2 := by
  rw [Real.rpow_two, sq_abs]

lemma abs_rpow_four (x : ℝ) : |x| ^ (4 : ℝ) = x ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Even.pow_abs (by decide : Even 4)]

/-- The Cauchy--Schwarz inequality for integrals of real functions. -/
theorem integral_mul_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have key : ∀ s : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂μ) * (s * s) + (-(2 * ∫ x, f x * g x ∂μ)) * s +
      ∫ x, g x ^ 2 ∂μ := by
    intro s
    have h : 0 ≤ ∫ x, (s * f x - g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have e : ∀ x, (s * f x - g x) ^ 2 = s * s * f x ^ 2 - 2 * s * (f x * g x) + g x ^ 2 :=
      fun x => by ring
    simp only [e] at h
    have i1 : Integrable (fun x => s * s * f x ^ 2) μ := hf.const_mul _
    have i2 : Integrable (fun x => 2 * s * (f x * g x)) μ := hfg.const_mul _
    have i3 : Integrable (fun x => s * s * f x ^ 2 - 2 * s * (f x * g x)) μ := i1.sub i2
    rw [integral_add i3 hg, integral_sub i1 i2, integral_const_mul, integral_const_mul] at h
    linarith
  have hd := discrim_le_zero key
  rw [discrim] at hd
  nlinarith

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

lemma integrable_abs_rpow_of_le {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (hs : Integrable (fun x : ℝ => |x| ^ s) ν) : Integrable (fun x : ℝ => |x| ^ r) ν := by
  have hb : Integrable (fun x : ℝ => 1 + |x| ^ s) ν := (integrable_const (1 : ℝ)).add hs
  refine hb.mono' (continuous_abs.measurable.pow_const r).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) r)]
  rcases le_total |x| 1 with h | h
  · have h1 := Real.rpow_le_one (abs_nonneg x) h hr
    have h2 := Real.rpow_nonneg (abs_nonneg x) s
    linarith
  · have h1 := Real.rpow_le_rpow_of_exponent_le h hrs
    linarith

/-- **Lyapunov's inequality**: `E|X|^r ≤ (E|X|^s)^{r/s}` for `0 < r ≤ s`. -/
theorem lyapunov_abs_rpow {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hs : Integrable (fun x : ℝ => |x| ^ s) ν) :
    ∫ x, |x| ^ r ∂ν ≤ (∫ x, |x| ^ s ∂ν) ^ (r / s) := by
  have hs0 : 0 < s := hr.trans_le hrs
  have hri := integrable_abs_rpow_of_le ν hr.le hrs hs
  have h1 : (1 : ℝ) ≤ s / r := by rw [le_div_iff₀ hr]; linarith
  have hcomp : ∀ x : ℝ, (|x| ^ r) ^ (s / r) = |x| ^ s := fun x => by
    rw [← Real.rpow_mul (abs_nonneg x)]
    congr 1
    field_simp
  have hgi : Integrable ((fun y : ℝ => y ^ (s / r)) ∘ fun x : ℝ => |x| ^ r) ν := by
    simpa only [Function.comp_def, hcomp] using hs
  have hJ := (convexOn_rpow h1).map_integral_le (μ := ν) (f := fun x : ℝ => |x| ^ r)
    (Real.continuous_rpow_const (by positivity)).continuousOn isClosed_Ici
    (ae_of_all _ fun x => Real.rpow_nonneg (abs_nonneg x) r) hri hgi
  simp only [hcomp] at hJ
  have h0 : 0 ≤ ∫ x, |x| ^ r ∂ν := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg x) r
  calc ∫ x, |x| ^ r ∂ν = ((∫ x, |x| ^ r ∂ν) ^ (s / r)) ^ (r / s) := by
        rw [← Real.rpow_mul h0, show s / r * (r / s) = 1 by field_simp, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hJ (by positivity)

/-- The measurable window `{a < |x| < b}`. -/
lemma measurableSet_window (a b : ℝ) : MeasurableSet {x : ℝ | a < |x| ∧ |x| < b} :=
  (measurableSet_lt measurable_const continuous_abs.measurable).inter
    (measurableSet_lt continuous_abs.measurable measurable_const)

/-- `E[X²; a < |X| < b] ≥ E X² - a² - E X⁴/b²` (proof of thm:transfer-moments). -/
theorem window_second_moment (hi2 : Integrable (fun x : ℝ => x ^ 2) ν)
    (hi4 : Integrable (fun x : ℝ => x ^ 4) ν) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ x, x ^ 2 ∂ν - a ^ 2 - (∫ x, x ^ 4 ∂ν) / b ^ 2 ≤
      ∫ x in {x : ℝ | a < |x| ∧ |x| < b}, x ^ 2 ∂ν := by
  set W := {x : ℝ | a < |x| ∧ |x| < b} with hWdef
  have hW : MeasurableSet W := measurableSet_window a b
  have hpt : ∀ x : ℝ, x ^ 2 ≤ W.indicator (fun x => x ^ 2) x + a ^ 2 + x ^ 4 / b ^ 2 := by
    intro x
    have h4 : 0 ≤ x ^ 4 / b ^ 2 := by positivity
    by_cases hx : x ∈ W
    · rw [Set.indicator_of_mem hx]
      nlinarith [sq_nonneg a]
    · rw [Set.indicator_of_notMem hx, zero_add]
      by_cases h1 : a < |x|
      · have h2 : b ≤ |x| := by
          by_contra h
          exact hx ⟨h1, not_le.mp h⟩
        have h3 : b ^ 2 ≤ x ^ 2 := by
          rw [← sq_abs x]
          exact pow_le_pow_left₀ hb.le h2 2
        have h5 : x ^ 2 ≤ x ^ 4 / b ^ 2 := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [sq_nonneg x]
        nlinarith [sq_nonneg a]
      · rw [not_lt] at h1
        have h2 : x ^ 2 ≤ a ^ 2 := by
          rw [← sq_abs x]
          exact pow_le_pow_left₀ (abs_nonneg x) h1 2
        linarith
  have iW : Integrable (fun x : ℝ => W.indicator (fun x => x ^ 2) x) ν := hi2.indicator hW
  have ia : Integrable (fun _ : ℝ => a ^ 2) ν := integrable_const _
  have iWa : Integrable (fun x : ℝ => W.indicator (fun x => x ^ 2) x + a ^ 2) ν := iW.add ia
  have i4 : Integrable (fun x : ℝ => x ^ 4 / b ^ 2) ν := hi4.div_const _
  have iall : Integrable (fun x : ℝ => W.indicator (fun x => x ^ 2) x + a ^ 2 + x ^ 4 / b ^ 2) ν :=
    iWa.add i4
  have h := integral_mono hi2 iall hpt
  rw [integral_add iWa i4, integral_add iW ia, integral_indicator hW, integral_const,
    integral_div, probReal_univ, one_smul] at h
  linarith

/-- `E[X²; W]² ≤ E X⁴ · P(W)` (Cauchy--Schwarz, proof of thm:transfer-moments). -/
theorem window_prob_lower (hi4 : Integrable (fun x : ℝ => x ^ 4) ν) {W : Set ℝ}
    (hW : MeasurableSet W) :
    (∫ x in W, x ^ 2 ∂ν) ^ 2 ≤ (∫ x, x ^ 4 ∂ν) * ν.real W := by
  have hg1 : ∀ x : ℝ, W.indicator (fun _ => (1 : ℝ)) x ^ 2 = W.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ W
    · rw [Set.indicator_of_mem hx]; norm_num
    · rw [Set.indicator_of_notMem hx]; norm_num
  have hfg : ∀ x : ℝ, x ^ 2 * W.indicator (fun _ => (1 : ℝ)) x = W.indicator (fun x => x ^ 2) x := by
    intro x
    by_cases hx : x ∈ W
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  have hf2 : ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 := fun x => by ring
  have i1 : Integrable (fun x : ℝ => W.indicator (fun _ => (1 : ℝ)) x) ν :=
    (integrable_const (1 : ℝ)).indicator hW
  have i2 : Integrable (fun x : ℝ => x ^ 2 * W.indicator (fun _ => (1 : ℝ)) x) ν := by
    refine hi4.add i1 |>.mono' ((measurable_id.pow_const 2).mul
      (measurable_const.indicator hW)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [hfg, Pi.add_apply]
    by_cases hx : x ∈ W
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Real.norm_of_nonneg (sq_nonneg x)]
      nlinarith [sq_nonneg (x ^ 2 - 1)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, norm_zero]
      positivity
  have h := integral_mul_sq_le ν (f := fun x : ℝ => x ^ 2)
    (g := fun x : ℝ => W.indicator (fun _ => (1 : ℝ)) x)
    (by simpa only [hf2] using hi4) (by simpa only [hg1] using i1) i2
  simp only [hf2, hg1, hfg] at h
  rw [integral_indicator hW, integral_indicator_const _ hW, smul_eq_mul, mul_one] at h
  exact h

end Kpz.Experiment
