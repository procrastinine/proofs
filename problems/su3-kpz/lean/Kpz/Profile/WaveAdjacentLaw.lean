module

public import Kpz.Profile.WaveAdjacentBounds
public import Kpz.Profile.WaveMomentumTent

/-!
# A ceiling for equal adjacent intervals

The overlap of intervals of length y whose left endpoints differ by
y - z is a triangular function of the displacement z. Normalizing by
y gives a bounded test. Thus an independent random dilation may have
any probability law, even one with infinite mean.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace Kpz.Profile.Adjacent

open UniformColour.Certificate

def height (μ : Measure ℝ) (y : ℝ) : ℝ := ∫ z, |y - z| ∂μ

def window (y z : ℝ) : ℝ := Clock.tent y (y-z) / y

variable {μ : Measure ℝ} {y b : ℝ}

lemma window_bounds (hy : 0 < y) (z : ℝ) : window y z ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (le_max_right _ _) hy.le, (div_le_iff₀ hy).mpr ?_⟩
  rw [one_mul]
  simpa only [abs_of_pos hy] using (le_abs_self _).trans (Clock.tent_bound y (y-z))

lemma window_zero (y : ℝ) : window y 0 = 0 := by simp [window,Clock.tent]

lemma window_scale (hb : 0 < b) (y z : ℝ) : window y (b*z) = window (y/b) z := by
  have h : y/b-z = (y-b*z)/b := by rw [sub_div,mul_div_cancel_left₀ _ hb.ne']
  unfold window Clock.tent
  have he := max_div_div_right hb.le (|y| - |y-b*z|) 0
  rw [zero_div] at he
  rw [h,abs_div,abs_div,abs_of_pos hb,← sub_div,he,div_div_div_cancel_right₀ hb.ne']

/-- A positive mean distance at the origin precludes a divergent first
moment, since a divergent Bochner integral is assigned the value zero. -/
theorem Calibrated.integrable (hc : Calibrated (height μ)) :
    Integrable (fun z : ℝ => z) μ := by
  rw [← integrable_norm_iff (by fun_prop)]
  simp only [Real.norm_eq_abs]
  by_contra hn
  have hh : 0 ∈ 0 :: Grid.nodes 2335 Grid.knots := by simp
  have hz := (Grid.enclose hh (hc 0 hh)).1
  have ht : 0 < Grid.lower 0 := by decide +kernel
  have hu : (0:ℝ) < Grid.lower 0 := by exact_mod_cast ht
  simp only [point,Nat.cast_zero,zero_div,height,zero_sub,abs_neg,integral_undef hn,
    mul_zero] at hz
  exact hu.not_ge hz

lemma height_even (hs : μ.map (fun z => -z) = μ) (y : ℝ) :
    height μ (-y) = height μ y := by
  unfold height
  conv_lhs =>
    rw [← hs,integral_map (by fun_prop)
      (show Measurable (fun z : ℝ => |-y-z|) by fun_prop).aestronglyMeasurable]
  simp only [neg_sub_neg,abs_sub_comm]

variable [IsProbabilityMeasure μ]

private theorem distance_integrable (hi : Integrable (fun z : ℝ => z) μ) (y : ℝ) :
    Integrable (fun z => |y-z|) μ := ((integrable_const _).sub hi).abs

theorem height_convex (hi : Integrable (fun z : ℝ => z) μ) :
    ConvexOn ℝ univ (height μ) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul,height]
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((distance_integrable hi x).const_mul a) ((distance_integrable hi y).const_mul b)]
  refine integral_mono (distance_integrable hi _) (Integrable.add
    ((distance_integrable hi x).const_mul a) ((distance_integrable hi y).const_mul b)) ?_
  intro z
  have h := abs_add_le (a*(x-z)) (b*(y-z))
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at h
  rwa [show a*(x-z)+b*(y-z) = a*x+b*y-z by
    rw [mul_sub,mul_sub,sub_add_sub_comm,← add_mul,hab,one_mul]] at h

private lemma doubling (hi : Integrable (fun z : ℝ => z) μ)
    (hs : μ.map (fun z => -z) = μ) (y : ℝ) :
    height μ (2*y) ≤ 2*height μ y := by
  have he : 2*height μ (2*y) ≤ 3*height μ y + height μ (-y) := by
    unfold height
    rw [← integral_const_mul,← integral_const_mul,← integral_add
      ((distance_integrable hi _).const_mul _) (distance_integrable hi _)]
    apply integral_mono ((distance_integrable hi _).const_mul _)
      (((distance_integrable hi _).const_mul _).add (distance_integrable hi _))
    intro z
    change 2*|2*y-z| ≤ 3*|y-z| + |-y-z|
    have h := abs_sub_le (3*(y-z)) 0 (-y-z)
    rw [sub_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),zero_sub,abs_neg,
      show 3*(y-z)-(-y-z) = 2*(2*y-z) by ring,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2)] at h
    exact h
  rw [height_even hs] at he
  linarith

/-- The calibrated sample at the origin suffices for all widths at
least 1.2. The finite convexity check handles the remaining widths. -/
theorem ratio_le (hs : μ.map (fun z => -z) = μ) (hc : Calibrated (height μ))
    (hy : 0 < y) : ratio (height μ) y ≤ ceiling := by
  rcases le_total y 1.2 with hu|hu
  · have hv := height_convex hc.integrable
    apply Grid.bound hc hv _ hy hu
    have he := hv.secant_mono_aux1 (mem_univ (-y)) (mem_univ y) (neg_lt_zero.mpr hy) hy
    rw [height_even hs] at he
    apply le_of_mul_le_mul_left _ hy
    linarith only [he]
  rw [ratio,div_le_iff₀ (by positivity)]
  unfold ceiling
  linarith only [hu,Grid.origin hc,doubling hc.integrable hs y]

/-- The test of adjacent intervals is an ordinary integral of a
nonnegative bounded function, including for laws with atoms. -/
theorem window_integral (hi : Integrable (fun z : ℝ => z) μ) (y : ℝ) :
    (∫ z, window y z ∂μ) = ratio (height μ) y := by
  have hz : Integrable (fun z : ℝ => |z|) μ := hi.abs
  have hu : Integrable (fun z : ℝ => |2*y-z|+|z|) μ :=
    (distance_integrable hi _).add hz
  have he (z : ℝ) : window y z = ((|2*y-z|+|z|)/2 - |y-z|)/y := by
    rw [window,← Clock.tent_abs, show y + (y-z) = 2*y-z by ring, sub_sub_cancel]
  simp_rw [he]
  rw [integral_div,integral_sub (hu.div_const _) (distance_integrable hi _),
    integral_div,integral_add (distance_integrable hi _) hz]
  simp only [ratio,height,zero_sub,abs_neg]
  ring

theorem window_le (hs : μ.map (fun z => -z) = μ) (hc : Calibrated (height μ))
    (hy : 0 < y) {b : ℝ} (hb : 0 ≤ b) :
    (∫ z, window y (b*z) ∂μ) ≤ ceiling := by
  rcases hb.eq_or_lt with rfl|hp
  · norm_num [window_zero,ceiling]
  simp_rw [window_scale hp]
  rw [window_integral hc.integrable]
  exact ratio_le hs hc (div_pos hy hp)

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {w : Ω → ℝ}

theorem product_integrable (hy : 0 < y) (hm : Measurable w) :
    Integrable (fun p : Ω × ℝ => window y (w p.1 * p.2)) (ν.prod μ) := by
  apply (integrable_const (μ := ν.prod μ) (1:ℝ)).mono' (by unfold window Clock.tent; fun_prop)
  refine .of_forall fun p => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (window_bounds hy _).1]
  exact (window_bounds hy _).2

/-- The same ceiling holds for arbitrary independent mixtures of
nonnegative widths. No moment condition is imposed on the mixing law. -/
theorem mixture_le (hs : μ.map (fun z => -z) = μ) (hc : Calibrated (height μ))
    (hy : 0 < y) (hm : Measurable w) (hw : ∀ᵐ ω ∂ν, 0 ≤ w ω) :
    (∫ ω, ∫ z, window y (w ω*z) ∂μ ∂ν) ≤ ceiling := by
  have h := integral_mono_ae (product_integrable (μ := μ) hy hm).integral_prod_left
    (integrable_const ceiling) (hw.mono fun _ hb => window_le hs hc hy hb)
  simpa only [integral_const,probReal_univ,one_smul] using h

/-- Equivalently, test the distribution of the product directly. -/
theorem product_law_le (hs : μ.map (fun z => -z) = μ) (hc : Calibrated (height μ))
    (hy : 0 < y) (hm : Measurable w) (hw : ∀ᵐ ω ∂ν, 0 ≤ w ω) :
    (∫ z, window y z ∂(ν.prod μ).map (fun p => w p.1*p.2)) ≤ ceiling := by
  rw [integral_map (by fun_prop)
      (show Measurable (window y) by unfold window Clock.tent; fun_prop).aestronglyMeasurable,
    integral_prod _ (product_integrable hy hm)]
  exact mixture_le hs hc hy hm hw

end Kpz.Profile.Adjacent
