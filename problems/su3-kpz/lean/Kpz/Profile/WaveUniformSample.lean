module

public import Kpz.Profile.WaveUniformSubmultiplicative
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Sampling a logarithmic stretch

First sample a random invertible matrix and then choose one of its
singular values uniformly. The logarithm has a probability law whose
second moment is the mean squared stretch divided by the dimension.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Matrix
open scoped ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {n : ℕ}

def size (ν : Measure Ξ) (A : Ξ → SquareMatrix n) := √(∫ ξ, stretchSq (A ξ) ∂ν)

structure Factor (ν : Measure Ξ) (n : ℕ) where
  value : Ξ → SquareMatrix n
  measurable : ∀ i j, Measurable (fun ξ => value ξ i j)
  invertible : ∀ᵐ ξ ∂ν, (value ξ).det ≠ 0

namespace Factor

variable (F : Factor ν n)

def sample (p : Ξ × Fin n) := logarithms (F.value p.1) p.2.val

lemma sample_measurable : Measurable F.sample :=
  measurable_from_prod_countable_left fun i => logarithms_measurable F.measurable i.val

lemma measurable_sq : Measurable (fun ξ => stretchSq (F.value ξ)) :=
  Finset.measurable_sum (Finset.range n) fun i _ => (logarithms_measurable F.measurable i).pow_const 2

variable [IsProbabilityMeasure ν]

def draw (ν : Measure Ξ) (n : ℕ) : Measure (Ξ × Fin n) :=
  (n:ℝ≥0∞)⁻¹ • ν.prod Measure.count

lemma draw_probability (ν : Measure Ξ) [IsProbabilityMeasure ν] (hn : 0 < n) :
    IsProbabilityMeasure (draw ν n) := by
  constructor
  rw [draw,smul_apply,smul_eq_mul,← univ_prod_univ,Measure.prod_prod,measure_univ,one_mul,
    Measure.count_apply_finite _ (finite_univ)]
  simpa using ENNReal.inv_mul_cancel (show (n:ℝ≥0∞) ≠ 0 by exact_mod_cast hn.ne')
    (ENNReal.natCast_ne_top n)

def law (hn : 0 < n) : ProbabilityMeasure ℝ :=
  ⟨Measure.map F.sample (draw ν n),by
    let _ := draw_probability ν hn
    constructor
    rw [Measure.map_apply F.sample_measurable MeasurableSet.univ,preimage_univ,measure_univ]⟩

omit [IsProbabilityMeasure ν] in
lemma draw_iff (hn : 0 < n) {G : Ξ × Fin n → ℝ} :
    Integrable G (draw ν n) ↔ Integrable G (ν.prod Measure.count) := by
  have hp : (n:ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  exact integrable_smul_measure (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (ENNReal.inv_ne_top.mpr hp)

lemma draw_integral (hn : 0 < n) {G : Ξ × Fin n → ℝ} (hi : Integrable G (draw ν n)) :
    (∫ p, G p ∂draw ν n) = (∫ ξ, ∑ i, G (ξ,i) ∂ν) / n := by
  rw [draw,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,
    ← div_eq_inv_mul,integral_prod G ((draw_iff hn).mp hi)]
  simp only [integral_count]

lemma law_iff (hn : 0 < n) {φ : ℝ → ℝ} (hm : Measurable φ) :
    Integrable φ (F.law hn : Measure ℝ) ↔ Integrable (φ ∘ F.sample) (draw ν n) :=
  integrable_map_measure hm.aestronglyMeasurable F.sample_measurable.aemeasurable

lemma law_integrable (hn : 0 < n) {φ : ℝ → ℝ} (hm : Measurable φ)
    (hi : Integrable φ (F.law hn : Measure ℝ)) :
    Integrable (φ ∘ F.sample) (ν.prod Measure.count) :=
  (draw_iff hn).mp ((F.law_iff hn hm).mp hi)

lemma law_eq (hn : 0 < n) {φ : ℝ → ℝ} (hm : Measurable φ) :
    (∫ x, φ x ∂(F.law hn : Measure ℝ)) = ∫ p, (φ ∘ F.sample) p ∂draw ν n :=
  integral_map F.sample_measurable.aemeasurable hm.aestronglyMeasurable

private lemma rankSum_eq (A : SquareMatrix n) (φ : ℝ → ℝ) :
    (∑ i : Fin n, φ (logarithms A i.val)) = ∑ i ∈ Finset.range n, φ (logarithms A i) :=
  Fin.sum_univ_eq_sum_range (fun i => φ (logarithms A i)) n

lemma law_integral (hn : 0 < n) {φ : ℝ → ℝ} (hm : Measurable φ)
    (hi : Integrable φ (F.law hn : Measure ℝ)) :
    (∫ x, φ x ∂(F.law hn : Measure ℝ)) =
      (∫ ξ, ∑ i ∈ Finset.range n, φ (logarithms (F.value ξ) i) ∂ν) / n := by
  rw [F.law_eq hn hm,draw_integral hn ((F.law_iff hn hm).mp hi)]
  simp only [Function.comp_def,sample,rankSum_eq]

lemma law_sum_mono (hn : 0 < n) {φ : ℝ → ℝ} (hm : Measurable φ) (hp : ∀ x, 0 ≤ φ x)
    {G : Ξ → ℝ} (hg : Integrable G ν)
    (hh : ∀ᵐ ξ ∂ν, ∑ i : Fin n, φ (logarithms (F.value ξ) i.val) ≤ G ξ) :
    Integrable φ (F.law hn : Measure ℝ) ∧
      (∫ x, φ x ∂(F.law hn : Measure ℝ)) ≤ (∫ ξ, G ξ ∂ν)/n := by
  let T := φ ∘ F.sample
  have ht : Measurable T := hm.comp F.sample_measurable
  have he (ξ : Ξ) : 0 ≤ ∑ i, T (ξ,i) := Finset.sum_nonneg fun _ _ => hp _
  have hu : Integrable (fun ξ => ∑ i, T (ξ,i)) ν :=
    hg.mono' (Finset.measurable_sum Finset.univ (fun i _ =>
      ht.comp (measurable_id.prodMk (measurable_const (a := i))))).aestronglyMeasurable
      (hh.mono fun ξ hc => by rw [Real.norm_of_nonneg (he ξ)]; exact hc)
  have hf : Integrable T (draw ν n) := by
    rw [draw_iff hn,integrable_prod_iff ht.aestronglyMeasurable]
    refine ⟨.of_forall fun _ => Integrable.of_finite,?_⟩
    have h₀ (p : Ξ × Fin n) : ‖T p‖ = T p := Real.norm_of_nonneg (hp _)
    simpa only [h₀,integral_count] using hu
  refine ⟨(F.law_iff hn hm).mpr hf,?_⟩
  rw [F.law_eq hn hm,draw_integral hn hf]
  exact div_le_div_of_nonneg_right (integral_mono_ae hu hg hh) (Nat.cast_nonneg _)

lemma law_mono (hn : 0 < n) {φ : ℝ → ℝ} (hm : Measurable φ) (hp : ∀ x, 0 ≤ φ x)
    {G : Ξ × Fin n → ℝ} (hi : Integrable G (draw ν n))
    (hh : ∀ᵐ ξ ∂ν, ∑ i : Fin n, φ (logarithms (F.value ξ) i.val) ≤ ∑ i, G (ξ,i)) :
    Integrable φ (F.law hn : Measure ℝ) ∧
      (∫ x, φ x ∂(F.law hn : Measure ℝ)) ≤ ∫ p, G p ∂draw ν n := by
  have hg : Integrable (fun ξ => ∑ i, G (ξ,i)) ν := by
    simpa only [integral_count] using ((draw_iff hn).mp hi).integral_prod_left
  rw [draw_integral hn hi]
  exact F.law_sum_mono hn hm hp hg hh

end Factor

private lemma from_moment {μ : ProbabilityMeasure ℝ} {r : ℝ} (hr : 0 < r)
    (hp : Integrable (fun x : ℝ => exp (r*x)) (μ : Measure ℝ))
    (hm : Integrable (fun x : ℝ => exp (-(r*x))) (μ : Measure ℝ)) :
    Integrable (fun x : ℝ => x^2) (μ : Measure ℝ) := by
  have hi := (hp.add hm).div_const (r^2)
  apply hi.mono' (by fun_prop)
  filter_upwards with x
  simp only [Real.norm_of_nonneg (sq_nonneg _),Pi.add_apply]
  rw [le_div_iff₀ (by positivity)]
  have he := log_quadratic (r*x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
  linarith only [he]

lemma Endpoint.integrable_sq {μ : ProbabilityMeasure ℝ} {m : ℝ} (h : Endpoint μ m) :
    Integrable (fun x : ℝ => x^2) (μ : Measure ℝ) :=
  from_moment (r := 1/2) (by norm_num)
    (by simpa only [one_div,inv_mul_eq_div] using h.forward)
    (by simpa only [one_div,inv_mul_eq_div,neg_div] using h.backward)

lemma Block.integrable_sq {μ : ProbabilityMeasure ℝ} {a b : ℝ} (h : Block μ a b) :
    Integrable (fun x : ℝ => x^2) (μ : Measure ℝ) :=
  from_moment (r := 2) (by norm_num) h.forward h.backward

namespace Factor

variable [IsProbabilityMeasure ν] (F : Factor ν n)

lemma integral_sq (hn : 0 < n)
    (hi : Integrable (fun x : ℝ => x^2) (F.law hn : Measure ℝ)) :
    Integrable (fun ξ => stretchSq (F.value ξ)) ν := by
  have hh := (F.law_integrable hn (by fun_prop) hi).integral_prod_left
  have he (A : SquareMatrix n) : (∑ i : Fin n, (logarithms A i.val)^2) = stretchSq A :=
    rankSum_eq A (fun x => x^2)
  simpa only [Function.comp_def,sample,integral_count,he] using hh

lemma rms (hn : 0 < n) (hi : Integrable (fun x : ℝ => x^2) (F.law hn : Measure ℝ)) :
    logRMS (F.law hn) = size ν F.value / √n := by
  rw [logRMS,F.law_integral hn (by fun_prop) hi]
  exact Real.sqrt_div (integral_nonneg (μ := ν) fun ξ => stretchSq_nonneg (F.value ξ)) _

end Factor

end Kpz.Profile.UniformColour.Certificate.Angular
