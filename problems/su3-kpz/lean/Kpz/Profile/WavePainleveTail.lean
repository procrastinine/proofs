module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Distinguishing two cubic tails at every scale

The two curvatures use a common spatial variable. Their corresponding
probability densities involve different factors of two. Transporting the
density with its Jacobian makes the comparison possible at every dilation,
including the unique scale where the exponential factors agree.
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace Kpz.Profile.Painleve

def Cubic (f : ℝ → ℝ) (n : ℕ) (r c : ℝ) : Prop :=
  Tendsto (fun x => f x * x^n * Real.exp (r*x^3)) atTop (𝓝 c)

def density (f : ℝ → ℝ) (a x : ℝ) := f (x/a)/(2*a)

def law (f : ℝ → ℝ) (a : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (density f a x))

variable {f g : ℝ → ℝ} {a c d r s : ℝ}

lemma measurable_density (hf : Measurable f) (a : ℝ) : Measurable (density f a) := by
  unfold density
  fun_prop

theorem law_dilation (hf : Measurable f) (ha : 0 < a) :
    (law f 1).map (fun x => a*x) = law f a := by
  let F := fun y => ENNReal.ofReal (f (y/a)/2)
  have hf' : Measurable F := by unfold F; fun_prop
  have hg : Measurable (fun x => a*x) := by fun_prop
  have h₁ : (fun x => ENNReal.ofReal (density f 1 x)) = fun x => F (a*x) := by
    funext x
    simp [density,F,mul_div_cancel_left₀ _ ha.ne']
  have h₂ : (fun x => ENNReal.ofReal (density f a x)) =
      fun x => ENNReal.ofReal |a⁻¹| * F x := by
    funext x
    unfold F
    rw [← ENNReal.ofReal_mul (abs_nonneg _),abs_of_pos (inv_pos.mpr ha)]
    congr 1
    unfold density
    ring
  ext u hu
  rw [law,law,h₁,h₂,Measure.map_apply hg hu,withDensity_apply _ (hg hu),
    withDensity_apply _ hu,← setLIntegral_map (μ := volume) hu hf' hg,
    Real.map_volume_mul_left ha.ne',Measure.restrict_smul,
    lintegral_smul_measure,lintegral_const_mul _ hf']
  rfl

namespace Cubic

lemma positive {n : ℕ} (h : Cubic f n r c) (hc : 0 < c) :
    ∀ᶠ x in atTop, 0 < f x := by
  unfold Cubic at h
  filter_upwards [eventually_gt_atTop (0:ℝ),h.eventually_const_lt hc] with x hx he
  exact pos_of_mul_pos_left (pos_of_mul_pos_left he (Real.exp_pos _).le) (by positivity)

theorem dilation {n : ℕ} (h : Cubic f n r c) (ha : 0 < a) :
    Cubic (density f a) n (r/a^3) (c*a^n/(2*a)) := by
  unfold Cubic at h ⊢
  have hd : Tendsto (fun x : ℝ => x/a) atTop atTop :=
    tendsto_id.atTop_div_const ha
  refine (((h.comp hd).mul_const (a^n)).div_const (2*a)).congr'
    (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply,density,div_pow]
  rw [show r * (x^3 / a^3) = r/a^3 * x^3 by ring]
  field_simp

lemma fourth_over_first (h : Cubic f 4 r c) (h' : Cubic g 1 s d)
    (hd : 0 < d) (hr : s ≤ r) :
    Tendsto (fun x => f x / g x) atTop (𝓝 0) := by
  have hg := h'.positive hd
  unfold Cubic at h h'
  have hz : Tendsto (fun x : ℝ => (x^3)⁻¹ * Real.exp (-(r-s)*x^3)) atTop (𝓝 0) := by
    have h₁ := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp
      (tendsto_pow_atTop (n := 3) (by decide))
    apply squeeze_zero' _ _ h₁
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
      positivity
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hr)) (by positivity)))
  have hi := (h.div h' hd.ne').mul hz
  rw [mul_zero] at hi
  refine hi.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),hg] with x hx hy
  simp only [Pi.div_apply,pow_one]
  rw [show -(r-s)*x^3 = s*x^3 - r*x^3 by ring,Real.exp_sub]
  field_simp

lemma first_over_fourth (h : Cubic f 1 r c) (h' : Cubic g 4 s d)
    (hd : 0 < d) (hr : s < r) :
    Tendsto (fun x => f x / g x) atTop (𝓝 0) := by
  have hg := h'.positive hd
  unfold Cubic at h h'
  have hs := sub_pos.mpr hr
  have hc := ((tendsto_pow_atTop (α := ℝ) (n := 3) (by decide))).const_mul_atTop hs
  have hz : Tendsto (fun x : ℝ => x^3 * Real.exp (-(r-s)*x^3)) atTop (𝓝 0) := by
    have h₁ := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hc).div_const (r-s)
    rw [zero_div] at h₁
    refine h₁.congr' (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply,pow_one, neg_mul]
    field_simp
  have hi := (h.div h' hd.ne').mul hz
  rw [mul_zero] at hi
  refine hi.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),hg] with x hx hy
  simp only [Pi.div_apply,pow_one]
  rw [show -(r-s)*x^3 = s*x^3 - r*x^3 by ring,Real.exp_sub]
  field_simp

lemma same_rate (h : Cubic f 4 r c) (h' : Cubic g 1 r d) (hd : 0 < d) :
    Tendsto (fun x => x^3 * (f x / g x)) atTop (𝓝 (c/d)) := by
  have hg := h'.positive hd
  unfold Cubic at h h'
  refine (h.div h' hd.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),hg] with x hx hy
  simp only [Pi.div_apply,pow_one]
  field_simp

end Cubic

private lemma different_density {a b : ℝ} (hf : Measurable f) (hg : Measurable g)
    (hp : ∀ᶠ x in atTop, 0 < density g b x)
    (ht : Tendsto (fun x => density f a x / density g b x) atTop (𝓝 0)) :
    law f a ≠ law g b := by
  intro he
  have he' := (withDensity_eq_iff_of_sigmaFinite
    (measurable_density hf a).ennreal_ofReal.aemeasurable
    (measurable_density hg b).ennreal_ofReal.aemeasurable).mp he
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hp.and (ht.eventually_lt_const zero_lt_one))
  have hzero := ae_iff.mp he'
  have hsub : Ioi m ⊆ {x | ¬ ENNReal.ofReal (density f a x) =
      ENNReal.ofReal (density g b x)} := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := hm x (le_of_lt hx)
    exact ((ENNReal.ofReal_lt_ofReal_iff h₁).mpr ((div_lt_one h₁).mp h₂)).ne
  have h₀ := measure_mono_null hsub hzero
  simp at h₀

/-- In the common spatial coordinate the first curvature has a one-power
    prefactor and the stationary curvature has a four-power prefactor. -/
structure TwoTails (B₀ B : ℝ → ℝ) : Prop where
  colour : Cubic B₀ 1 (8/27) (Real.sqrt 3 / Real.pi)
  stationary : Cubic B 4 (8/27) (27 * Real.sqrt 3 / (2 * Real.pi))

namespace TwoTails

variable {B₀ B : ℝ → ℝ} (h : TwoTails B₀ B)
include h

theorem narrower (ha : 0 < a) (ha' : a ≤ 2) :
    Tendsto (fun x => density B a x / density B₀ 2 x) atTop (𝓝 0) := by
  refine (h.stationary.dilation ha).fourth_over_first
    (h.colour.dilation (by norm_num : (0:ℝ)<2)) (by positivity) ?_
  gcongr

theorem wider (ha : 2 < a) :
    Tendsto (fun x => density B₀ 2 x / density B a x) atTop (𝓝 0) := by
  have ha' := lt_trans (by norm_num : (0:ℝ)<2) ha
  refine (h.colour.dilation (by norm_num : (0:ℝ)<2)).first_over_fourth
    (h.stationary.dilation ha') (by positivity) ?_
  gcongr

theorem matched :
    Tendsto (fun x => x^3 * (density B 2 x / density B₀ 2 x)) atTop (𝓝 108) := by
  have h' := (h.stationary.dilation (by norm_num : (0:ℝ)<2)).same_rate
    (h.colour.dilation (by norm_num : (0:ℝ)<2)) (by positivity)
  convert h' using 2
  field_simp
  ring

theorem no_dilation (h₀ : Measurable B₀) (hB : Measurable B) (ha : 0 < a) :
    (law B 1).map (fun x => a*x) ≠ law B₀ 2 := by
  rw [law_dilation hB ha]
  rcases le_or_gt a 2 with ha'|ha'
  · exact different_density hB h₀
      ((h.colour.dilation (by norm_num : (0:ℝ)<2)).positive (by positivity)) (h.narrower ha ha')
  · exact (different_density h₀ hB
      ((h.stationary.dilation ha).positive (by positivity)) (h.wider ha')).symm

end TwoTails

end Kpz.Profile.Painleve
