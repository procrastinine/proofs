import Kpz.Noise.Cauchy
import Mathlib.Analysis.Fourier.Inversion

/-! The characteristic function of the Cauchy law (used in thm:noise-diffusion (ii)).

The manuscript's proof of (ii) passes from the Cauchy limit of the rescaled frequency law to the
limit `F_∞(εp, τ₀/ε²) → e^{-𝒟p²τ₀}` of its cosine transform; this uses the value
`∫ cos(sy) dy / (π (1 + y²)) = e^{-|s|}` (`cauchyInt_cos`). It is proved by Fourier inversion:
the Fourier transform of `e^{-|x|}` is `2 / (1 + (2πξ)²)` (`fourier_expAbs`).

The file also records the elementary tail estimate used with it: for the truncated linear
function `y ↦ min(2, δ|y|)` the Cauchy integral tends to `0` as `δ ↓ 0`
(`tendsto_cauchyInt_tailFn`), and `|cos a - cos b| ≤ min(2, |a - b|)`. -/

noncomputable section
open MeasureTheory Filter Topology Real
open scoped FourierTransform

namespace Kpz.Noise

/-- The function `x ↦ e^{-|x|}`, with complex values. -/
def expAbs (x : ℝ) : ℂ := ((Real.exp (-|x|) : ℝ) : ℂ)

theorem continuous_expAbs : Continuous expAbs := by
  unfold expAbs; fun_prop

theorem exp_neg_abs_le (x : ℝ) : Real.exp (-|x|) ≤ 2 * (1 + x ^ 2)⁻¹ := by
  have h := Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
  rw [sq_abs] at h
  have hpos : 0 < 1 + x ^ 2 := by positivity
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  calc (1 : ℝ) = 2 * (1 + x ^ 2)⁻¹ * ((1 + x ^ 2) / 2) := by field_simp
    _ ≤ 2 * (1 + x ^ 2)⁻¹ * Real.exp |x| := by
        gcongr
        nlinarith [abs_nonneg x]

theorem integrable_expAbs : Integrable expAbs := by
  refine ((integrable_inv_one_add_sq).const_mul 2).mono' continuous_expAbs.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [expAbs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact exp_neg_abs_le x

/-- The Fourier transform of `e^{-|x|}` (with Mathlib's convention `e^{-2πixξ}`). -/
theorem fourier_expAbs (ξ : ℝ) :
    𝓕 expAbs ξ = ((2 * (1 + (2 * π * ξ) ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  set g := fun v : ℝ => Complex.exp (↑(-2 * π * v * ξ) * Complex.I) • expAbs v with hgdef
  have hg : Integrable g := by
    refine integrable_expAbs.norm.mono' ?_ (Eventually.of_forall fun v => ?_)
    · exact (by rw [hgdef]; unfold expAbs; fun_prop : Continuous g).aestronglyMeasurable
    · rw [hgdef, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hg.integrableOn hg.integrableOn]
  have h1 : ∫ v in Set.Ioi (0 : ℝ), g v =
      ∫ v in Set.Ioi (0 : ℝ), Complex.exp ((-1 - 2 * π * ξ * Complex.I) * v) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
    simp only [hgdef, expAbs, smul_eq_mul]
    rw [abs_of_pos (Set.mem_Ioi.1 hv), Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : ∫ v in Set.Iic (0 : ℝ), g v =
      ∫ v in Set.Iic (0 : ℝ), Complex.exp ((1 - 2 * π * ξ * Complex.I) * v) := by
    refine setIntegral_congr_fun measurableSet_Iic fun v hv => ?_
    simp only [hgdef, expAbs, smul_eq_mul]
    rw [abs_of_nonpos (Set.mem_Iic.1 hv), Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h1, h2, integral_exp_mul_complex_Ioi (by simp) 0, integral_exp_mul_complex_Iic (by simp) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  set z : ℝ := 2 * π * ξ with hz
  have e1 : (1 - 2 * π * ξ * Complex.I) = 1 - (z : ℂ) * Complex.I := by rw [hz]; push_cast; ring
  have e2 : (-1 - 2 * π * ξ * Complex.I) = -(1 + (z : ℂ) * Complex.I) := by
    rw [hz]; push_cast; ring
  have hA : (1 - (z : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hB : (1 + (z : ℂ) * Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hC : (1 + (z : ℂ) ^ 2) ≠ 0 := by
    have : (1 + (z : ℂ) ^ 2) = ((1 + z ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_ne_zero]
    positivity
  rw [e1, e2]
  push_cast
  rw [neg_div_neg_eq]
  have hprod : (1 - (z : ℂ) * Complex.I) * (1 + (z : ℂ) * Complex.I) = 1 + (z : ℂ) ^ 2 := by
    ring_nf
    rw [Complex.I_sq]
    ring
  field_simp
  linear_combination (2 : ℂ) * hprod + 4 * (z : ℂ) ^ 2 * Complex.I_sq

theorem integrable_fourier_expAbs : Integrable (𝓕 expAbs) := by
  have : 𝓕 expAbs = fun ξ => ((2 * (1 + (2 * π * ξ) ^ 2)⁻¹ : ℝ) : ℂ) := funext fourier_expAbs
  rw [this]
  exact ((integrable_inv_one_add_sq.comp_mul_left' (R := 2 * π) (by positivity)).const_mul
    2).ofReal

/-- Fourier inversion for `e^{-|x|}`: `e^{-|x|} = ∫ e^{ixy} dy / (π (1 + y²))`. -/
theorem expAbs_eq_integral (x : ℝ) :
    expAbs x = ∫ y : ℝ, Complex.exp (↑(y * x) * Complex.I) * ((1 / (π * (1 + y ^ 2)) : ℝ) : ℂ) := by
  have hinv := congrFun (Continuous.fourierInv_fourier_eq continuous_expAbs integrable_expAbs
    integrable_fourier_expAbs) x
  rw [← hinv, Real.fourierInv_eq']
  set G : ℝ → ℂ := fun y => Complex.exp (↑(y * x) * Complex.I) •
    ((2 * (1 + y ^ 2)⁻¹ : ℝ) : ℂ) with hG
  have e : (fun v : ℝ => Complex.exp (↑(2 * π * inner ℝ v x) * Complex.I) • 𝓕 expAbs v) =
      fun v => G (2 * π * v) := by
    funext v
    rw [fourier_expAbs, hG]
    simp only [RCLike.inner_apply, conj_trivial, mul_assoc]
    rw [mul_comm x v]
  rw [e, Measure.integral_comp_mul_left G (2 * π), ← integral_smul]
  congr 1
  funext y
  rw [hG]
  simp only [smul_eq_mul, Complex.real_smul]
  have hpi : 0 < π := Real.pi_pos
  rw [abs_of_pos (by positivity : (0 : ℝ) < (2 * π)⁻¹)]
  have h1 : 0 < 1 + y ^ 2 := by positivity
  push_cast
  field_simp

theorem integrable_cexp_cauchy (x : ℝ) :
    Integrable fun y : ℝ =>
      Complex.exp (↑(y * x) * Complex.I) * ((1 / (π * (1 + y ^ 2)) : ℝ) : ℂ) := by
  have hc : Continuous fun y : ℝ => 1 / (π * (1 + y ^ 2)) :=
    continuous_const.div (continuous_const.mul (continuous_const.add (continuous_pow 2)))
      fun y => (cauchy_den_pos y).ne'
  refine (integrable_cauchy (F := fun _ => (1 : ℝ)) continuous_const (M := 1)
    (fun _ => by simp)).mono'
    ((by fun_prop : Continuous fun y : ℝ => Complex.exp (↑(y * x) * Complex.I)).mul
      (Complex.continuous_ofReal.comp hc)).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by have := cauchy_den_pos y; positivity)]

/-- **The characteristic function of the Cauchy law**: `∫ cos(ys) dy / (π (1 + y²)) = e^{-|s|}`. -/
theorem cauchyInt_cos (s : ℝ) : cauchyInt (fun y => Real.cos (y * s)) = Real.exp (-|s|) := by
  have h := congrArg Complex.re (expAbs_eq_integral s)
  rw [expAbs, Complex.ofReal_re] at h
  rw [h, ← RCLike.re_to_complex, ← integral_re (integrable_cexp_cauchy s)]
  unfold cauchyInt
  congr 1
  funext y
  rw [RCLike.re_to_complex, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
  ring

/-! ### The tail estimate -/

/-- The truncated linear function `y ↦ min(2, δ|y|)`. -/
def tailFn (δ y : ℝ) : ℝ := min 2 (δ * |y|)

theorem continuous_tailFn (δ : ℝ) : Continuous (tailFn δ) := by
  unfold tailFn; fun_prop

theorem abs_tailFn_le {δ : ℝ} (hδ : 0 ≤ δ) (y : ℝ) : |tailFn δ y| ≤ 2 := by
  unfold tailFn
  rw [abs_of_nonneg (le_min (by norm_num) (by positivity))]
  exact min_le_left _ _

theorem tendsto_cauchyInt_tailFn :
    Tendsto (fun δ => cauchyInt (tailFn δ)) (𝓝[>] 0) (𝓝 0) := by
  have h0 : ∫ y, tailFn 0 y / (π * (1 + y ^ 2)) = 0 := by simp [tailFn]
  have hden : Continuous fun y : ℝ => π * (1 + y ^ 2) :=
    continuous_const.mul (continuous_const.add (continuous_pow 2))
  have H : Tendsto (fun δ => ∫ y, tailFn δ y / (π * (1 + y ^ 2))) (𝓝[>] 0)
      (𝓝 (∫ y, tailFn 0 y / (π * (1 + y ^ 2)))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => 2 / (π * (1 + y ^ 2)))
      (Eventually.of_forall fun δ => ((continuous_tailFn δ).div hden
        fun y => (cauchy_den_pos y).ne').aestronglyMeasurable) ?_
      (integrable_cauchy (F := fun _ => (2 : ℝ)) continuous_const (M := 2)
        (fun _ => by norm_num))
      (Eventually.of_forall fun y => ?_)
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (cauchy_den_pos y)]
      exact div_le_div_of_nonneg_right (abs_tailFn_le (le_of_lt hδ) y) (cauchy_den_pos y).le
    · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have : Continuous fun δ : ℝ => tailFn δ y / (π * (1 + y ^ 2)) := by
        unfold tailFn
        exact (continuous_const.min (continuous_id.mul continuous_const)).div_const _
      exact this.tendsto 0
  rw [h0] at H
  exact H

theorem abs_cos_sub_cos_le_tailFn {a b δ : ℝ} (y : ℝ) (h : |a - b| ≤ δ) :
    |Real.cos (y * a) - Real.cos (y * b)| ≤ tailFn δ y := by
  unfold tailFn
  refine le_min ?_ ?_
  · calc |Real.cos (y * a) - Real.cos (y * b)| ≤ |Real.cos (y * a)| + |Real.cos (y * b)| :=
          abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  · calc |Real.cos (y * a) - Real.cos (y * b)| ≤ |y * a - y * b| := Real.abs_cos_sub_cos_le _ _
      _ = |y| * |a - b| := by rw [← mul_sub, abs_mul]
      _ ≤ |y| * δ := mul_le_mul_of_nonneg_left h (abs_nonneg y)
      _ = δ * |y| := mul_comm _ _

end Kpz.Noise
