import Kpz.Transport.MomentsKernel
import Kpz.Setting.CharFun

/-!
# A finite-frequency test for the current spectrum

The integral of a triangular test against a finite measure can be
read from the cosine transform. Interpolation between a uniform
bound and a quadratic error has a simple cost because two fractional
moment integrals control the resulting test.
-/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.Optical
open Kpz.Setting Kpz.Transport

variable {μ ν : Measure ℝ}

def tent (r x : ℝ) : ℝ := max (r - |x|) 0

lemma tent_measurable (r : ℝ) : Measurable (tent r) := by unfold tent; fun_prop

lemma tent_nonneg (r x : ℝ) : 0 ≤ tent r x := le_max_right _ _

lemma tent_le {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : tent r x ≤ r :=
  max_le (sub_le_self _ (abs_nonneg _)) hr

lemma tent_integrable [IsFiniteMeasure μ] {r : ℝ} (hr : 0 ≤ r) :
    Integrable (tent r) μ :=
  (integrable_const r).mono' (tent_measurable r).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (tent_nonneg _ _)]; exact tent_le hr _)

private lemma tent_abs {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    (|x+r| + |x-r| - 2*|x|)/2 = tent r x := by
  unfold tent
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx,abs_of_nonneg (show 0 ≤ x+r by linarith)]
    rcases le_total x r with h|h
    · rw [abs_of_nonpos (by linarith : x-r ≤ 0),max_eq_left (by linarith)]
      ring
    rw [abs_of_nonneg (by linarith : 0 ≤ x-r),max_eq_right (by linarith)]
    ring
  rw [abs_of_nonpos hx,abs_of_nonpos (show x-r ≤ 0 by linarith)]
  rcases le_total (-x) r with h|h
  · rw [abs_of_nonneg (by linarith : 0 ≤ x+r),max_eq_left (by linarith)]
    ring
  rw [abs_of_nonpos (by linarith : x+r ≤ 0),max_eq_right (by linarith)]
  ring

private def freq (p r t : ℝ) := (1 - Real.cos (t*r)) * weight p t

private lemma freq_integral {p : ℝ} (hp : 0 < p) (hp' : p < 2) (r : ℝ) :
    IntegrableOn (freq p r) (Ioi 0) ∧
    (∫ t in Ioi 0, freq p r t) = |r|^p * momentNormalizer p :=
  fractionalKernel_dilate hp hp' r

private lemma freq_nonneg (p r t : ℝ) : 0 ≤ freq p r t :=
  mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (weight_nonneg _ _)

private lemma tent_inversion {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    (∫ t in Ioi 0, freq 1 r t * Real.cos (x*t)) = momentNormalizer 1 * tent r x := by
  have h (t : ℝ) : freq 1 r t * Real.cos (x*t) =
      (freq 1 (x+r) t + freq 1 (x-r) t - 2*freq 1 x t)/2 := by
    unfold freq
    rw [mul_add,mul_sub,mul_comm x t,Real.cos_add,Real.cos_sub]
    ring
  have hd := freq_integral (p := 1) zero_lt_one (by norm_num)
  simp_rw [h]
  have hsum : Integrable (fun t => freq 1 (x+r) t + freq 1 (x-r) t) (volume.restrict (Ioi 0)) :=
    (hd (x+r)).1.add (hd (x-r)).1
  rw [integral_div, integral_sub hsum ((hd _).1.const_mul 2),
    integral_add (hd _).1 (hd _).1, integral_const_mul,
    (hd _).2, (hd _).2, (hd _).2, ← tent_abs hr]
  simp only [Real.rpow_one]
  ring

private lemma tent_formula (μ : Measure ℝ) [IsFiniteMeasure μ] {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun t => freq 1 r t * (charFun μ t).re) (Ioi 0) ∧
    (∫ t in Ioi 0, freq 1 r t * (charFun μ t).re) =
      momentNormalizer 1 * ∫ x, tent r x ∂μ := by
  have hi : Integrable (Function.uncurry fun t x => freq 1 r t * Real.cos (x*t))
      ((volume.restrict (Ioi 0)).prod μ) := by
    have h := (freq_integral (p := 1) zero_lt_one (by norm_num) r).1
    refine (Integrable.comp_fst h μ).mono' ?_ (ae_of_all _ fun p => ?_)
    · unfold Function.uncurry freq weight
      fun_prop
    simp only [Function.uncurry,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (freq_nonneg _ _ _)]
    exact mul_le_of_le_one_right (freq_nonneg _ _ _) (Real.abs_cos_le_one _)
  have he (t : ℝ) : (∫ x, freq 1 r t * Real.cos (x*t) ∂μ) = freq 1 r t * (charFun μ t).re := by
    rw [integral_const_mul,integral_cos_eq_re_charFun]
  constructor
  · simpa only [IntegrableOn,Function.uncurry,he] using hi.integral_prod_left
  · have h := integral_integral_swap hi
    simp_rw [he,tent_inversion hr,integral_const_mul] at h
    exact h

private lemma freq_half {r t : ℝ} (ht : 0 < t) :
    freq 1 r t * t^(1/2:ℝ) = freq (1/2) r t := by
  rw [freq,mul_assoc,weight,abs_of_pos ht,← Real.rpow_add ht,
    show (-1:ℝ) - 1 + 1/2 = -1 - 1/2 by norm_num,freq,weight,abs_of_pos ht]

private lemma interpolated {B a t x : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (ht : 0 < t) (hB : 0 ≤ B) (hb : |x| ≤ B) (he : |x| ≤ B*a^4*(1+t^2)) :
    |x| ≤ B*a * (1 + t^(1/2:ℝ)) := by
  let s := t^(1/2:ℝ)
  have hs : 0 ≤ s := Real.rpow_nonneg ht.le _
  have hs2 : s^2 = t := by unfold s; rw [← Real.rpow_mul_natCast ht.le]; norm_num
  change |x| ≤ B*a*(1+s)
  rcases le_total 1 (a*s) with h|h
  · exact hb.trans (by nlinarith [mul_le_mul_of_nonneg_left h hB])
  have h₁ : a^4 ≤ a := pow_le_of_le_one ha.le ha1 (by decide)
  have h₂ : (a*s)^4 ≤ a*s := pow_le_of_le_one (by positivity) h (by decide)
  refine he.trans ?_
  rw [←hs2]
  linear_combination B*h₁ + B*h₂

def tentConstant : ℝ :=
  2 * (momentNormalizer 1 + momentNormalizer (1/2)) / momentNormalizer 1

lemma tentConstant_pos : 0 < tentConstant := by
  have := momentNormalizer_pos (by norm_num : (0:ℝ)<1) (by norm_num)
  have := momentNormalizer_pos (by norm_num : (0:ℝ)<1/2) (by norm_num)
  unfold tentConstant
  positivity

/-- A nonuniform quadratic bound on the cosine transform is enough
for a uniform bound on all triangular tests with radius at most two. -/
lemma tent_bound [IsFiniteMeasure μ] [IsFiniteMeasure ν] {r B a : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 2) (ha : 0 < a) (ha1 : a ≤ 1)
    (hB : 0 ≤ B) (hb : ∀ t, |(charFun μ t).re - (charFun ν t).re| ≤ B)
    (he : ∀ t, |(charFun μ t).re - (charFun ν t).re| ≤ B*a^4*(1+t^2)) :
    |(∫ x, tent r x ∂μ) - ∫ x, tent r x ∂ν| ≤ tentConstant * B*a := by
  have h₁ := freq_integral (p := 1) zero_lt_one (by norm_num) r
  have h₂ := freq_integral (p := 1/2) (by norm_num) (by norm_num) r
  have hx := momentNormalizer_pos (p := 1) zero_lt_one (by norm_num)
  have hy := momentNormalizer_pos (p := 1/2) (by norm_num) (by norm_num)
  have ht : r^(1/2:ℝ) ≤ 2 := by
    have hs : (r^(1/2:ℝ))^2 = r := by rw [← Real.rpow_mul_natCast hr]; norm_num
    nlinarith
  let g : ℝ → ℝ := fun t => B*a*(freq 1 r t + freq (1/2) r t)
  have hg : IntegrableOn g (Ioi 0) := (h₁.1.add h₂.1).const_mul _
  have he' : (∫ t in Ioi 0, g t) ≤ momentNormalizer 1 * (tentConstant * B*a) := by
    unfold g tentConstant
    rw [integral_const_mul,integral_add h₁.1 h₂.1,h₁.2,h₂.2,abs_of_nonneg hr,Real.rpow_one]
    calc
      _ ≤ B*a*(2*momentNormalizer 1 + 2*momentNormalizer (1/2)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right hr' hx.le)
          (mul_le_mul_of_nonneg_right ht hy.le)) (by positivity)
      _ = _ := by field_simp
  have hμ := tent_formula μ hr
  have hν := tent_formula ν hr
  apply le_of_mul_le_mul_left _ hx
  rw [← abs_of_pos hx,←abs_mul,abs_of_pos hx,mul_sub,←hμ.2,←hν.2,
    ← integral_sub hμ.1 hν.1,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hg (g := g) ?_).trans he'
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [Real.norm_eq_abs, ← mul_sub,abs_mul,abs_of_nonneg (freq_nonneg _ _ _)]
  have hi := interpolated ha ha1 ht hB (hb t) (he t)
  refine (mul_le_mul_of_nonneg_left hi (freq_nonneg 1 r t)).trans_eq ?_
  unfold g
  rw [←freq_half ht]
  ring

end Kpz.Profile.Optical
