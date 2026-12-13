import Kpz.Profile.WaveUniformFourier
import Kpz.Profile.ScatterOpticalSymmetry
import Kpz.Profile.WaveVarianceMoment

/-!
# Recovering local integrals of the current quotient

The covariance is the cosine transform of a nonnegative function.
Its value at zero gives the total mass. After normalization, the
Lévy theorem therefore gives convergence of the mass in every
bounded interval. No spatial derivative of the covariance is needed.
-/

noncomputable section

open Real Set Filter MeasureTheory FourierTransform
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour

open Painleve

structure Quotient (G : ℝ → ℝ) : Prop where
  measurable : Measurable G
  integrable : Integrable G
  even : Function.Even G
  nonneg : ∀ x, 0 ≤ G x
  positive : 0 < ∫ x, G x

variable {g : ℝ → ℝ} {G : ℕ → ℝ → ℝ} {μ : ProbabilityMeasure ℝ}

namespace Quotient

variable (hg : Quotient g)

def normalized (g : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (g x / ∫ y, g y)

include hg

lemma normalized_prob : IsProbabilityMeasure (normalized g) := by
  constructor
  have hn : 0 ≤ᵐ[volume] fun x => g x / ∫ y, g y :=
    .of_forall fun x => div_nonneg (hg.nonneg x) hg.positive.le
  rw [normalized,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hg.integrable.div_const _) hn,integral_div,
    div_self hg.positive.ne',ENNReal.ofReal_one]

lemma normalized_real (A : Set ℝ) (hA : MeasurableSet A) :
    (normalized g).real A = (∫ x in A, g x) / ∫ y, g y := by
  have hn : 0 ≤ᵐ[volume.restrict A] fun x => g x / ∫ y, g y :=
    .of_forall fun x => div_nonneg (hg.nonneg x) hg.positive.le
  rw [Measure.real,normalized,withDensity_apply _ hA,
    ← integral_eq_lintegral_of_nonneg_ae hn
      (hg.integrable.integrableOn.div_const _).aestronglyMeasurable,integral_div]

lemma normalized_characteristic (p : ℝ) :
    charFun (normalized g) p = ((cosine g p / ∫ x, g x : ℝ) : ℂ) := by
  have := hg.normalized_prob
  have hm : Measurable (fun x => ENNReal.ofReal (g x / ∫ y, g y)) :=
    (hg.measurable.div_const _).ennreal_ofReal
  have hs : (normalized g).map (fun x => -x) = normalized g :=
    Optical.symmetric_density (Measure.map_neg_eq_self volume) hm (fun x => by rw [hg.even])
  have he := Optical.symmetric_charFun hs p
  rw [charFun_neg] at he
  rw [← Complex.conj_eq_iff_re.mp he,← Kpz.Setting.integral_cos_eq_re_charFun]
  rw [normalized,integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  congr 1
  rw [cosine,← integral_div]
  exact integral_congr_ae (.of_forall fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (hg.nonneg x) hg.positive.le),smul_eq_mul,mul_comm x p]
    ring)

lemma interval_recover (A : Set ℝ) (hA : MeasurableSet A) :
    (normalized g).real A * (∫ x, g x) = ∫ x in A, g x := by
  rw [hg.normalized_real A hA,div_mul_cancel₀ _ hg.positive.ne']

end Quotient

lemma mass_limit (h : ∀ x, Tendsto (fun d => gamma (G d) x) atTop (𝓝 (gamma g x))) :
    Tendsto (fun d => ∫ x, G d x) atTop (𝓝 (∫ x, g x)) := by
  have ht := (h 0).const_mul π
  simp only [← cosine_gamma,cosine_zero] at ht
  exact ht

theorem interval_limit (hg : Quotient g) (hG : ∀ᶠ d in atTop, Quotient (G d))
    (h : ∀ x, Tendsto (fun d => gamma (G d) x) atTop (𝓝 (gamma g x)))
    {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun d => ∫ x in Icc a b, G d x) atTop (𝓝 (∫ x in Icc a b, g x)) := by
  classical
  let ν : ProbabilityMeasure ℝ := ⟨Quotient.normalized g,hg.normalized_prob⟩
  let P : ℕ → ProbabilityMeasure ℝ := fun d =>
    if hd : Quotient (G d) then ⟨Quotient.normalized (G d),hd.normalized_prob⟩ else ν
  have he (d : ℕ) (hd : Quotient (G d)) : (P d : Measure ℝ) = Quotient.normalized (G d) := by
    simp [P,hd]
  have hp : Tendsto P atTop (𝓝 ν) := by
    apply Frequency.tendsto_of_characteristic
    intro t
    rw [show (ν : Measure ℝ) = Quotient.normalized g from rfl,hg.normalized_characteristic,
      cosine_gamma]
    have hu := ((h t).const_mul π).div (mass_limit h) hg.positive.ne'
    refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hu).congr' ?_
    filter_upwards [hG] with d hd
    rw [he d hd,hd.normalized_characteristic,cosine_gamma]
    rfl
  have hz : (ν : Measure ℝ) (frontier (Icc a b)) = 0 := by
    rw [frontier_Icc hab]
    exact withDensity_absolutelyContinuous volume _ (Set.Finite.measure_zero (by simp : ({a,b} : Set ℝ).Finite) volume)
  have hs := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hp hz
  have hu := ((ENNReal.tendsto_toReal (measure_ne_top (ν : Measure ℝ) (Icc a b))).comp hs).mul
    (mass_limit h)
  rw [← hg.interval_recover _ measurableSet_Icc]
  refine hu.congr' ?_
  filter_upwards [hG] with d hd
  rw [Function.comp_apply,he d hd]
  exact hd.interval_recover _ measurableSet_Icc

end Kpz.Profile.UniformColour
