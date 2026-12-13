import Kpz.Profile.ScatterCdfFourier
import Kpz.Profile.ScatterCdfDerivative
import Kpz.Profile.ScatterCdfIntervals
import Kpz.Transport.MomentsInverse

/-!
# Fourier inversion and the cumulative frequency distribution

For an integrable characteristic function, the cosine primitive
is the translated first absolute moment. Differentiating gives an
exact density formula and a uniform rate for interval probabilities.
All uses of integrability of the characteristic function are explicit.
-/

noncomputable section
open Matrix Real MeasureTheory Filter Set
open scoped Topology ENNReal
namespace Kpz.Profile
open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ : ProbabilityMeasure ℝ}

namespace Frequency

lemma first_cosine (hμ : FrequencyLaw G μ)
    (hi : IntegrableOn (fun t => (1-(charFun (μ : Measure ℝ) t).re)*weight 1 t) (Ioi 0)) (x : ℝ) :
    IntegrableOn (Cosine.integrand (frequencyResponse G) x) (Ioi 0) ∧
    translatedMoment μ 1 x = Cosine.primitive (frequencyResponse G) x := by
  have hs (t : ℝ) : (charFun (μ : Measure ℝ) t).im = 0 := by rw [hμ,Complex.ofReal_im]
  have h := shifted_integrable (by norm_num : (0:ℝ)<1) (by norm_num) hi hs x
  have he := (cosine_moment zero_lt_one (by norm_num) h).2
  have hr (t : ℝ) : (charFun (shifted μ x) t).re = frequencyResponse G t*cos (t*x) := by
    rw [shifted_characteristic _ _ _ (hs _),hμ,Complex.ofReal_re]
  simp only [hr] at h he
  refine ⟨h,?_⟩
  rw [Cosine.primitive,eq_div_iff (momentNormalizer_pos (by norm_num : (0:ℝ)<1)
    (by norm_num)).ne',←shifted_moment,mul_comm]
  exact he.symm

lemma first_derivative (hμ : FrequencyLaw G μ)
    (hi : IntegrableOn (fun t => (1-(charFun (μ : Measure ℝ) t).re)*weight 1 t) (Ioi 0))
    (hc : Continuous (frequencyResponse G)) (hF : IntegrableOn (frequencyResponse G) (Ioi 0))
    (x : ℝ) : HasDerivAt (translatedMoment μ 1) (Cosine.slope (frequencyResponse G) x) x := by
  have he : translatedMoment μ 1 = Cosine.primitive (frequencyResponse G) :=
    funext fun z => (first_cosine hμ hi z).2
  rw [he]
  exact Cosine.primitive_derivative hc hF (first_cosine hμ hi x).1

lemma density_integral {f : ℝ → ℝ} (hc : Continuous f) (hf : ∀ x, 0 ≤ f x)
    (hl : (μ : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (f x))) :
    Integrable f ∧ ∀ s : Set ℝ, MeasurableSet s → (μ : Measure ℝ).real s = ∫ t in s, f t := by
  have hi : Integrable f := by
    refine ⟨hc.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ hf)).mpr ?_⟩
    have h := measure_lt_top (μ : Measure ℝ) univ
    rwa [hl,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at h
  refine ⟨hi,?_⟩
  intro s hs
  rw [measureReal_def,hl,withDensity_apply _ hs,
    ←ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ hf),
    ENNReal.toReal_ofReal (integral_nonneg hf)]

end Frequency
open Frequency

theorem StrongLimit.frequency_density (H : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (hF : IntegrableOn (frequencyResponse G) (Ioi 0)) :
    let ρ := Cosine.density (frequencyResponse G)
    Continuous ρ ∧ Function.Even ρ ∧ (∀ x, 0 ≤ ρ x ∧ ρ x ≤ Cosine.bound (frequencyResponse G)) ∧
      NullSingletonClass (μ : Measure ℝ) ∧
      (μ : Measure ℝ) = volume.withDensity (fun x => ENNReal.ofReal (ρ x)) ∧
      Integrable ρ ∧ ∀ s : Set ℝ, MeasurableSet s → (μ : Measure ℝ).real s = ∫ t in s, ρ t := by
  intro ρ
  have hi := H.frequency_integrable hd hq h₀ ht hμ zero_lt_one (by norm_num)
  have hx := Step.first_frequency H hd hq h₀ ht hμ
  have hc : Continuous (frequencyResponse G) :=
    H.response_continuous.comp (continuous_abs.rpow_const (fun _ => Or.inr (by norm_num : (2/3:ℝ) ≥ 0)))
  have hD := first_derivative hμ hi hc hF
  have hf := cdf_derivative hx hD (Cosine.slope_derivative hc hF)
  have hp := density_nonnegative hf
  have hl := measure_density (Cosine.density_continuous hF) hf
  exact ⟨Cosine.density_continuous hF,Cosine.density_even _,fun x =>
    ⟨hp x,(le_abs_self _).trans (Cosine.density_bound hF x)⟩,
    null_singleton_of_derivative hx hD,hl,density_integral (Cosine.density_continuous hF) hp hl⟩

theorem StrongLimit.frequency_small_interval (H : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (hF : IntegrableOn (frequencyResponse G) (Ioi 0))
    (x t : ℝ) (ht' : 0 < t) :
    (μ : Measure ℝ).real (Icc x (x+t)) ≤ Cosine.bound (frequencyResponse G)*t := by
  obtain ⟨_,_,hp,_,_,hi,he⟩ := H.frequency_density hd hq h₀ ht hμ hF
  rw [he _ measurableSet_Icc]
  let C := Cosine.bound (frequencyResponse G)
  have hic : IntegrableOn (fun _ : ℝ => C) (Icc x (x+t)) := continuous_const.integrableOn_Icc
  refine (setIntegral_mono_on hi.integrableOn hic
    measurableSet_Icc (fun x _ => (hp x).2)).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc,add_sub_cancel_left,
    max_eq_left ht'.le,mul_comm]

theorem StrongLimit.frequency_negative_moment (H : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (hF : IntegrableOn (frequencyResponse G) (Ioi 0)) {p : ℝ} (h₁ : -1 < p) (h₂ : p < 0) :
    Integrable (fun x => |x|^p) (μ : Measure ℝ) := by
  obtain ⟨M,hM⟩ := negative_moment_of_small_ball h₂ (by linarith : -p < 1)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (Cosine.bound_nonneg (frequencyResponse G))) zero_le_one
  refine (hM μ (by simp) ?_).1
  intro v hv
  have hh := H.frequency_small_interval hd hq h₀ ht hμ hF (-v) (2*v) (by positivity)
  rw [show -v+2*v=v by ring] at hh
  rw [Real.rpow_one]
  exact hh.trans_eq (by ring)

theorem StrongLimit.frequency_cdf (H : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ)
    (hF : IntegrableOn (frequencyResponse G) (Ioi 0)) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℝ, k ≠ 0 → ∀ s : Set ℝ, OrdConnected s →
      |(rescaledFrequency hq h₀ ht k : Measure ℝ).real s - (μ : Measure ℝ).real s| ≤
        C*|k|^η :=
  H.frequency_cdf_concentration hd hq h₀ ht hμ (Cosine.bound_nonneg _) zero_lt_one
    (fun x t ht' => by rw [Real.rpow_one];exact H.frequency_small_interval hd hq h₀ ht hμ hF x t ht')

end Kpz.Profile
