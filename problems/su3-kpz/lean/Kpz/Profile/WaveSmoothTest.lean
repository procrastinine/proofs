import Kpz.Profile.WaveKernel

/-!
# Testing a second moment after rapidity integration

Since the test on the probability space is independent of rapidity,
Fubini's theorem allows us to integrate in rapidity first. Thus a
bound on a mean square gives a first-moment bound for every such test.
-/

noncomputable section

open Filter Topology Set MeasureTheory Real

namespace Kpz.Profile.Cut.Smear

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {w : Ω → ℝ → ℂ} {Z : Ω → ℂ} {g f : ℝ → ℝ} {L E a b x t : ℝ}


lemma norm_average_le {F : Ω → ℝ} {G : Ω → ℝ} (hG : Integrable (fun z => (G z)^2) μ)
    (h : ∀ z, |F z| ≤ L*G z) (hL : 0 < L) (hE : 0 < E)
    (hb : (∫ z, G z^2 ∂μ) ≤ E^2) : |∫ z, F z ∂μ| ≤ L*E := by
  have h₁ : |∫ z, F z ∂μ| ≤ ∫ z, L/(2*E)*(G z^2+E^2) ∂μ := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((hG.add (integrable_const _)).const_mul _) ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    refine (h z).trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith only [mul_nonneg hL.le (sq_nonneg (G z-E))]
  rw [integral_const_mul,integral_add hG (integrable_const _),integral_const] at h₁
  simp only [probReal_univ,one_smul] at h₁
  refine h₁.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hb _) (by positivity)).trans_eq ?_)
  field_simp
  ring

omit [MeasurableSpace Ω] in
lemma test_modulus (hw : ∀ z u, ‖w z u‖ ≤ 2) (hZ : ∀ z, ‖Z z‖ ≤ 1) (z : Ω) (u : ℝ) :
    |(Z z * w z u).im| ≤ 2 := by
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hZ z)).trans (hw z u)

lemma test_mean (hw : ∀ z u, ‖w z u‖ ≤ 2) (hZ : ∀ z, ‖Z z‖ ≤ 1) (u : ℝ) :
    |∫ z, (Z z*w z u).im ∂μ| ≤ 2 := by
  rw [← Real.norm_eq_abs]
  have h := norm_integral_le_of_norm_le (μ := μ) (f := fun z => (Z z*w z u).im)
    (integrable_const (2:ℝ)) (.of_forall fun z => (Real.norm_eq_abs _).le.trans (test_modulus hw hZ z u))
  simpa using h

theorem test_local (hm : Measurable (Function.uncurry w)) (hw : ∀ z u, ‖w z u‖ ≤ 2)
    (hz : Measurable Z) (hZ : ∀ z, ‖Z z‖ ≤ 1) (hf : Measurable f)
    (hL : 0 < L) (hE : 0 < E) (hb : ∀ u, |f u| ≤ L)
    (hi : ∀ F : ℝ → ℂ, Measurable F → (∀ u ∈ Icc a b, ‖F u‖ ≤ 1) →
      (∫ z, ‖∫ u in Icc a b, F u*w z u‖^2 ∂μ) ≤ E^2) :
    |∫ u in Icc a b, f u * (∫ z, (Z z*w z u).im ∂μ)| ≤ L*E := by
  let ν := (volume : Measure ℝ).restrict (Icc a b)
  let G := fun z u => (Z z*w z u).im
  let F := fun u => ((f u/L:ℝ):ℂ)
  let H := fun z => ∫ u, F u*w z u ∂ν
  have hG : Measurable (Function.uncurry G) := ((hz.comp measurable_fst).mul hm).im
  have h₀ : Integrable f ν := (integrable_const L).mono' hf.aestronglyMeasurable
    (.of_forall fun u => (Real.norm_eq_abs _).le.trans (hb u))
  have hF : Measurable F := Complex.continuous_ofReal.measurable.comp (hf.div_const L)
  have h₁ (u) : ‖F u‖ ≤ 1 := by
    unfold F
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hL]
    exact (div_le_one hL).mpr (hb u)
  have h₂ (z) : Integrable (fun u => F u*w z u) ν := by
    refine (integrable_const (2:ℝ)).mono'
      (hF.mul (hm.comp measurable_prodMk_left)).aestronglyMeasurable ?_
    filter_upwards with u
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h₁ u)).trans (hw z u)
  have h₃ : Integrable (fun z => ‖H z‖^2) μ := by
    have hp : Measurable (fun t : Ω × ℝ => F t.2 * w t.1 t.2) :=
      (hF.comp measurable_snd).mul hm
    have hq : Measurable H := hp.stronglyMeasurable.integral_prod_right'.measurable
    refine (integrable_const ((∫ _ : ℝ, (2:ℝ) ∂ν)^2)).mono'
      (hq.norm.pow_const _).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_of_norm_le (integrable_const _) ?_) 2
    filter_upwards with u
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h₁ u)).trans (hw z u)
  have h₄ := weighted_mean (μ := μ) (g := G) h₀ hG (test_modulus hw hZ)
  rw [← h₄.2.1]
  refine norm_average_le h₃ (fun z => ?_) hL hE (hi F hF (fun u _ => h₁ u))
  have h₅ : weighted ν f G z = L * (Z z * H z).im := by
    unfold weighted H
    have him : (∫ u, (Z z * (F u*w z u)).im ∂ν) =
        (∫ u, Z z * (F u*w z u) ∂ν).im := integral_im ((h₂ z).const_mul (Z z))
    rw [← integral_const_mul,← him,← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [G,F,Complex.mul_im,Complex.mul_re,
      Complex.ofReal_im,Complex.ofReal_re]
    field_simp
    ring
  rw [h₅,abs_mul,abs_of_pos hL]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans ?_) hL.le
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hZ z)

end Kpz.Profile.Cut.Smear
