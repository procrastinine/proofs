import Kpz.Profile.JetStrip

/-!
# Bounds on the edges of the contour

Exponential growth with exponent one is allowed. This also permits
polynomial losses in the rapidity when the logarithm of a row is tested.
-/
noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet
open Complex
open scoped Topology Interval

namespace Strip


variable {f : ℂ → ℂ} {C : ℝ}

def Growth (f : ℂ → ℂ) (C : ℝ) : Prop :=
  ∀ z, inside z → ‖f z‖ ≤ C * Real.exp |z.re|

lemma Growth.nonneg (hg : Growth f C) : 0 ≤ C := by
  have h := hg 0 (by norm_num [inside])
  simpa using (norm_nonneg _).trans h

lemma Growth.sub (hg : Growth f C) :
    Growth (fun z => f z - f 0) (2*C) := by
  intro z hz
  have h := hg 0 (by norm_num [inside])
  simp only [zero_re,abs_zero,Real.exp_zero,mul_one] at h
  have hh : 1 ≤ Real.exp |z.re| := Real.one_le_exp_iff.mpr (abs_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hh hg.nonneg
  exact (norm_sub_le _ _).trans (by linarith [hg z hz])

lemma fast (x : ℝ) : (1+|x|)^2 * Real.exp |x| ≤ Real.exp (π*|x|) := by
  have h : 1+|x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
  calc
    _ ≤ Real.exp |x| ^ 2 * Real.exp |x| := by gcongr
    _ = Real.exp (3 * |x|) := by rw [sq,←Real.exp_add,←Real.exp_add]; ring_nf
    _ ≤ _ := by gcongr; exact Real.pi_gt_three.le

lemma sh_norm (z : ℂ) :
    Real.exp (π*|z.re|) - Real.exp (-(π*|z.re|)) ≤ 2*‖sh z‖ := by
  unfold sh
  rw [Complex.sinh, norm_div]
  norm_num only [Complex.norm_ofNat]
  have h := norm_sub_norm_le (Complex.exp (π*z)) (Complex.exp (-(π*z)))
  have h' := norm_sub_norm_le (Complex.exp (-(π*z))) (Complex.exp (π*z))
  rw [norm_sub_rev] at h'
  simp only [Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul] at h h'
  rcases le_total 0 z.re with hz|hz
  · rw [abs_of_nonneg hz]
    linarith
  · rw [abs_of_nonpos hz,mul_neg,neg_neg]
    linarith

lemma sh_lower {z : ℂ} (hz : 1 ≤ |z.re|) :
    Real.exp (π*|z.re|) ≤ 4*‖sh z‖ := by
  have h : 3 ≤ π*|z.re| := by nlinarith [Real.pi_gt_three]
  have h' : Real.exp (-(π*|z.re|)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith [sh_norm z,Real.add_one_le_exp (π*|z.re|)]

lemma quotient_norm (hg : Growth f C) {z : ℂ} (hz : inside z) (hx : 1 ≤ |z.re|) :
    ‖quot f z‖ ≤ 8 * C * (1/(1+|z.re|)^2) := by
  have hn : z ≠ 0 := by intro h; norm_num [h] at hx
  have h0 := hg.nonneg
  have h1 := hg.sub z hz
  have h2 := sh_lower hx
  rw [quot_eq _ hn,norm_div,div_le_iff₀ (norm_pos_iff.mpr (sh_ne hz hn))]
  calc
    _ ≤ 2*C * Real.exp |z.re| := h1
    _ = 2*C * (1/(1+|z.re|)^2) * ((1+|z.re|)^2 * Real.exp |z.re|) := by field_simp
    _ ≤ 2*C * (1/(1+|z.re|)^2) * (4*‖sh z‖) := by
      exact mul_le_mul_of_nonneg_left ((fast _).trans h2) (by positivity)
    _ = _ := by ring

lemma strip_lower (x : ℝ) : Real.exp (π*|x|) ≤ 2 * Real.cosh (π*x) := by
  rw [Real.cosh_eq]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    linarith [Real.exp_pos (-(π*x))]
  · rw [abs_of_nonpos hx,mul_neg]
    linarith [Real.exp_pos (π*x)]

lemma weighted_norm (hg : Growth f C) (x : ℝ) {y : ℝ} (hy : |y| ≤ 1/2) :
    ‖(strip x:ℂ) * f (edge x y)‖ ≤ C * (1/(1+|x|)^2) := by
  have h1 := hg (edge x y) (by simpa only [inside,edge_im] using hy)
  rw [edge_re] at h1
  have h0 := hg.nonneg
  rw [norm_mul, norm_real,Real.norm_eq_abs,abs_of_pos (strip_pos _),strip,inv_mul_le_iff₀
    (mul_pos (by norm_num) (Real.cosh_pos _))]
  calc
    _ ≤ C * Real.exp |x| := h1
    _ = ((1+|x|)^2 * Real.exp |x|) * (C * (1/(1+|x|)^2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((fast _).trans (strip_lower x)) (by positivity)

lemma edge_integrable (hf : ∀ z, inside z → AnalyticAt ℂ f z)
    (hg : Growth f C) {y : ℝ} (hy : |y| ≤ 1/2) :
    Integrable (fun x => (strip x:ℂ)*f (edge x y)) := by
  have hc : Continuous (fun x => f (edge x y)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hf _ (by simpa [inside] using hy : inside (edge x y))).continuousAt.comp (f := fun u => edge u y)
        (show ContinuousAt (fun u => edge u y) x by unfold edge; fun_prop)
  exact ((cauchy_kernel (show (0:ℝ)<1 by norm_num)).1.const_mul C).mono'
    ((strip_measurable.complex_ofReal.mul hc.measurable).aestronglyMeasurable)
    (.of_forall fun x => weighted_norm hg x hy)

def verticalIntegral (f : ℂ → ℂ) (r : ℝ) :=
  ∫ y : ℝ in (-1/2:ℝ)..1/2, quot f (edge r y)

lemma vertical_integral_bound (hg : Growth f C) {r : ℝ} (hr : 1 ≤ |r|) :
    ‖verticalIntegral f r‖ ≤ 8 * C * (1/(1+|r|)^2) := by
  unfold verticalIntegral
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 8*C*(1/(1+|r|)^2)) ?_).trans_eq ?_
  · intro y hy
    rw [uIoc_of_le (by norm_num),mem_Ioc] at hy
    have h : inside (edge r y) := by
      rw [inside,edge_im,abs_le]
      exact ⟨by linarith [hy.1],hy.2⟩
    have hv := quotient_norm hg h (by simpa only [edge_re] using hr)
    rw [edge_re] at hv
    exact hv
  · norm_num

lemma vertical_limit {l : Filter ℝ} (hg : Growth f C) {u : ℝ → ℝ}
    (hu : Tendsto (fun t => |u t|) l atTop) :
    Tendsto (fun r => verticalIntegral f (u r)) l (𝓝 0) := by
  have hh : Tendsto (fun t => (1+|u t|)^2) l atTop := tendsto_atTop_mono
    (fun t => by nlinarith [abs_nonneg (u t)]) hu
  have ht : Tendsto (fun t => 8*C*(1/(1+|u t|)^2)) l (𝓝 0) := by
    simp only [one_div]
    simpa using hh.inv_tendsto_atTop.const_mul (8*C)
  exact squeeze_zero_norm' (hu.eventually (eventually_ge_atTop 1) |>.mono
    (fun t ht' => vertical_integral_bound hg ht')) ht

end Strip
end Kpz.Profile.Cut.Jet
