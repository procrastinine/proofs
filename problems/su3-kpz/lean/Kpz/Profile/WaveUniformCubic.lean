module

public import Kpz.Profile.WavePainleveTail
public import Kpz.Profile.WaveUniformPair
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Analyticity from cubic spatial tails

Every exponential tilt of an even, continuous density with a cubic tail
is integrable. The complex moment generating function thus gives a
real-analytic cosine transform. A positive tail also makes the maximum
at zero strict.
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology

namespace Kpz.Profile.UniformColour

open MeasureTheory ProbabilityTheory Painleve
open scoped ENNReal

variable {f : ℝ → ℝ} {n : ℕ} {r c : ℝ}

private lemma cubic_tilt_tail (h : Cubic f n r c) (hr : 0 < r)
    (hf : ∀ x, 0 ≤ f x) (t : ℝ) :
    ∀ᶠ x in atTop, f x * exp (|t| * x) ≤ (c+1) * exp (-1*x^2) := by
  unfold Cubic at h
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop ((|t|+1)/r),
    h.eventually_lt_const (show c < c+1 by linarith)] with x hx he hu
  have h₀ := hf x
  have h₁ : 0 ≤ x := zero_le_one.trans hx
  have h₂ : f x * exp (r*x^3) ≤ c+1 :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h₀ (one_le_pow₀ hx)) (exp_pos _).le).trans hu.le
  have h₃ : |t| * x ≤ r*x^3 + -1*x^2 := by
    have hv := mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mp he) (sq_nonneg x)
    nlinarith only [hv, mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h₁ hx) (abs_nonneg t)]
  calc
    _ ≤ f x * exp (r*x^3 + -1*x^2) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₃) h₀
    _ ≤ _ := by
      rw [exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₂ (exp_pos _).le

theorem cubic_tilt (h : Cubic f n r c) (hr : 0 < r)
    (hc : Continuous f) (he : Function.Even f) (hf : ∀ x, 0 ≤ f x) (t : ℝ) :
    Integrable (fun x => f x * exp (t*x)) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (cubic_tilt_tail h hr hf t)
  let F := fun x => f x * exp (t*x)
  have hF : Continuous F := by unfold F; fun_prop
  have h₁ : IntegrableOn F (Icc (-M) M) := hF.integrableOn_Icc
  have h₂ : IntegrableOn F (Icc (-M) M)ᶜ := by
    refine ((integrable_exp_neg_mul_sq zero_lt_one).const_mul (c+1)).integrableOn.mono'
      hF.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a := -M) (b := M)).compl] with x hx
    have hM' : M ≤ |x| :=
      le_of_not_gt fun h' => hx (Ioo_subset_Icc_self (abs_lt.mp h'))
    have hh := hM |x| hM'
    have hfx : f |x| = f x := by
      rcases le_total 0 x with h'|h'
      · rw [abs_of_nonneg h']
      · rw [abs_of_nonpos h', he]
    rw [hfx, sq_abs] at hh
    unfold F
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf x) (exp_pos _).le)]
    exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (by rw [← abs_mul]; exact le_abs_self _)) (hf x)).trans hh
  simpa only [union_compl_self, integrableOn_univ] using h₁.union h₂

theorem cubic_char_analytic (h : Cubic f n r c) (hr : 0 < r)
    (hc : Continuous f) (he : Function.Even f) (hf : ∀ x, 0 ≤ f x)
    (μ : Measure ℝ) (hμ : μ = volume.withDensity fun x => ENNReal.ofReal (f x)) :
    AnalyticOnNhd ℝ (fun t : ℝ => (charFun μ t).re) univ := by
  have hall : integrableExpSet id μ = univ := by
    apply eq_univ_of_forall
    intro t
    change Integrable (fun x : ℝ => exp (t*x)) μ
    rw [hμ, integrable_withDensity_iff_integrable_smul' hc.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (hf _), smul_eq_mul] using cubic_tilt h hr hc he hf t
  have hconst : (fun t : ℝ => (charFun μ t).re) =
      fun t : ℝ => (complexMGF id μ (t*Complex.I)).re := by
    funext t
    rw [complexMGF_id_mul_I]
  rw [hconst]
  intro t _
  have hm : AnalyticAt ℂ (complexMGF id μ) ((t:ℂ) * Complex.I) :=
    analyticAt_complexMGF (by rw [hall, interior_univ]; exact mem_univ _)
  exact (hm.comp (f := fun z => z * Complex.I) (x := (t:ℂ)) (show AnalyticAt ℂ (fun z => z * Complex.I) (t:ℂ)
    from analyticAt_id.mul analyticAt_const)).re_ofReal

end Kpz.Profile.UniformColour
