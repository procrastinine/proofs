module

public import Kpz.Profile.WaveAngleLift
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Recovering a first absolute moment from small phase increments

The dyadic approximants to the absolute value are bounded functions.
Each increase is controlled by the cosine loss at the next frequency,
so a geometric bound on those losses suffices even for an unbounded
observable.
-/

@[expose] public section
noncomputable section

open Real Filter MeasureTheory Set
open scoped Topology

namespace Kpz.Headline.Static.Dyadic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
  {A r δ : ℝ}

def sine (n : ℕ) (x : ℝ) := (2:ℝ)^n*|sin (x/2^n)|

lemma nonneg (n : ℕ) (x : ℝ) : 0 ≤ sine n x := by unfold sine; positivity

lemma successor (n : ℕ) (x : ℝ) :
    sine (n+1) x ≤ sine n x + 2^(n+1)*(1-cos (x/2^(n+1))) := by
  let v := x/(2:ℝ)^(n+1)
  have he : x/2^n = 2*v := by unfold v; rw [pow_succ]; field_simp
  unfold sine
  rw [he,sin_two_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := mul_le_of_le_one_right (sub_nonneg.mpr (cos_le_one v)) (abs_sin_le_one v)
  have hh := mul_le_mul_of_nonneg_left (le_abs_self (cos v)) (abs_nonneg (sin v))
  rw [show x/2^(n+1) = v from rfl,pow_succ]
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^n),
    mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2^n)]

lemma limit (x : ℝ) : Tendsto (fun n => sine n x) atTop (𝓝 |x|) := by
  have ht : Tendsto (fun n : ℕ => x/2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hs := ((Real.continuous_sinc.tendsto 0).comp ht).abs.const_mul |x|
  rw [Real.sinc_zero,abs_one,mul_one] at hs
  refine hs.congr' (.of_forall fun n => ?_)
  simp only [Function.comp_apply,sine,Real.sinc]
  by_cases hx : x = 0
  · simp [hx]
  rw [ite_eq_right (div_ne_zero hx (by positivity)),abs_div,abs_div,
    abs_of_pos (by positivity : (0:ℝ)<2^n)]
  field_simp

lemma initial (hd : 0 < δ) (x : ℝ) : sine 0 x ≤ δ+(1-cos x)/δ := by
  simp only [sine,pow_zero,div_one,one_mul]
  rw [←sub_le_iff_le_add',le_div_iff₀ hd]
  nlinarith only [sq_nonneg (δ-|sin x|),sq_abs (sin x),sin_sq_add_cos_sq x,
    sq_nonneg (1-cos x),sq_nonneg δ]

variable [IsFiniteMeasure μ]

lemma sine_integrable (hm : Measurable X) (n : ℕ) :
    Integrable (fun y => sine n (X y)) μ := by
  refine (integrable_const (2^n:ℝ)).mono' (by unfold sine; fun_prop) (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (nonneg _ _)]
  exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)

lemma cosine_integrable (hm : Measurable X) (n : ℕ) :
    Integrable (fun y => 1-cos (X y/2^n)) μ := by
  refine (integrable_const (2:ℝ)).mono' (by fun_prop) (.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
  linarith only [neg_one_le_cos (X y/2^n)]

/-- The time frequencies in this test are precisely the reciprocals
of powers of two. -/
theorem moment (hm : Measurable X) (hd : 0 < δ) (ha : 0 ≤ A) (hr : 0 ≤ r) (hr' : r < 1)
    (hb : ∀ n : ℕ, 2^n * (∫ y, 1-cos (X y/2^n) ∂μ) ≤ A*r^n) :
    Integrable (fun y => |X y|) μ ∧ (∫ y, |X y| ∂μ) ≤
      2*(μ.real univ*δ+A/δ+A/(1-r)) := by
  let f (n : ℕ) := fun y => sine n (X y)
  have hi (n) : Integrable (f n) μ := sine_integrable hm n
  have h (n : ℕ) : (∫ y, f n y ∂μ) ≤ μ.real univ*δ+A/δ+
      A/(1-r)*(1-r^n) := by
    induction n with
    | zero =>
      have h₀ := integral_mono (hi 0) ((integrable_const δ).add ((cosine_integrable hm 0).div_const δ))
        (fun y => by simpa [f] using initial hd (X y))
      simp only [Pi.add_apply] at h₀
      rw [integral_add (integrable_const _) ((cosine_integrable hm 0).div_const δ),
        integral_const,smul_eq_mul,integral_div] at h₀
      simp only [pow_zero,div_one,sub_self,mul_zero,add_zero] at h₀ ⊢
      exact h₀.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (by simpa using hb 0) hd.le))
    | succ n ih =>
      have h₀ := integral_mono (hi (n+1))
        ((hi n).add ((cosine_integrable hm (n+1)).const_mul (2^(n+1))))
        (fun y => successor n (X y))
      simp only [Pi.add_apply] at h₀
      rw [integral_add (hi n) ((cosine_integrable hm (n+1)).const_mul _),integral_const_mul] at h₀
      refine h₀.trans ((add_le_add ih (hb (n+1))).trans ?_)
      have he := div_mul_cancel₀ A (sub_ne_zero.mpr hr'.ne')
      rw [pow_succ]
      nlinarith only [congrArg (· * r^n) he, mul_nonneg (mul_nonneg ha (pow_nonneg hr n))
        (sub_nonneg.mpr hr'.le)]
  refine Kpz.Profile.Cut.Angle.integral_bound (f := fun n y => 2*f n y)
    (continuous_abs.measurable.comp hm).aestronglyMeasurable (.of_forall fun _ => abs_nonneg _)
    (fun n => (hi n).const_mul _) (fun n => .of_forall fun y =>
      mul_nonneg (by norm_num) (nonneg n _)) ?_ ?_
  · apply Eventually.of_forall
    intro y
    by_cases h₀ : X y = 0
    · exact .of_forall fun n => by simp [f,sine,h₀]
    have hpos := abs_pos.mpr h₀
    exact ((limit (X y)).const_mul 2).eventually (le_mem_nhds (by linarith))
  intro n
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ((h n).trans ?_) (by norm_num)
  exact add_le_add le_rfl (mul_le_of_le_one_right (div_nonneg ha (sub_nonneg.mpr hr'.le))
    (sub_le_self _ (pow_nonneg hr n)))

end Kpz.Headline.Static.Dyadic
