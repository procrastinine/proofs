import Kpz.Profile.WaveUniformMoment
import Kpz.Profile.WaveUniformValues

/-!
# Recovering the frequency law from the covariance

The quotient may have a narrow peak at zero. Away from zero the
two-thirds moment gives a uniform modulus, so the mass on arbitrarily
short intervals determines its value. The response itself has this
modulus at every momentum, including the origin.
-/

noncomputable section

open Real Set Filter MeasureTheory FourierTransform
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour

open Kpz.Setting Kpz.Transport
variable {g : ℝ → ℝ} {G : ℕ → ℝ → ℝ} {μ : ProbabilityMeasure ℝ}
  {P : ℕ → ProbabilityMeasure ℝ}

structure Converges (G : ℕ → ℝ → ℝ) (P : ℕ → ProbabilityMeasure ℝ)
    (g : ℝ → ℝ) (μ : ProbabilityMeasure ℝ) : Prop where
  target : Quotient g
  law : FrequencyLaw g μ
  sequence : ∀ᶠ d in atTop, Quotient (G d) ∧ FrequencyLaw (G d) (P d)
  covariance : ∀ x, Tendsto (fun d => gamma (G d) x) atTop (𝓝 (gamma g x))

lemma quotient_of_response {p : ℝ} (hp : p ≠ 0) (g : ℝ → ℝ) :
    g p = (1-response g p)*(p^2)⁻¹ := by
  rw [response,sub_sub_cancel,mul_comm,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero 2 hp),one_mul]

lemma continuous_away (hc : Continuous (response g)) {p : ℝ} (hp : p ≠ 0) :
    ContinuousAt g p := by
  have hu : Tendsto (fun q : ℝ => (1-response g q)*(q^2)⁻¹) (𝓝 p)
      (𝓝 ((1-response g p)*(p^2)⁻¹)) :=
    ((tendsto_const_nhds.sub (hc.tendsto p))).mul
      ((tendsto_id.pow 2).inv₀ (pow_ne_zero 2 hp))
  rw [← quotient_of_response hp] at hu
  exact hu.congr' ((eventually_ne_nhds hp).mono fun _ h => (quotient_of_response h g).symm)

private lemma away_bound (g : ℝ → ℝ) {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : |response g p| ≤ 1) :
    |g q-g p| ≤ |response g q-response g p| * |(q^2)⁻¹| + 2 * |(q^2)⁻¹ - (p^2)⁻¹| := by
  have he : g q-g p = (response g p-response g q)*(q^2)⁻¹ +
      (1-response g p)*((q^2)⁻¹ - (p^2)⁻¹) := by
    rw [quotient_of_response hq g,quotient_of_response hp g]
    ring
  have hn : |1-response g p| ≤ 2 :=
    (abs_sub _ _).trans (by rw [abs_one]; linarith)
  rw [he,abs_sub_comm (response g q)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hn (abs_nonneg _))

section

variable (hG : ∀ᶠ d in atTop, Quotient (G d) ∧ FrequencyLaw (G d) (P d))
    (hv : ∀ x, Tendsto (fun d => gamma (G d) x) atTop (𝓝 (gamma g x)))
include hG hv

private lemma response_flat (p : ℝ) : FlatAt (fun d => response (G d)) p := by
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 p
  have hs : Tendsto (fun i : ℕ × ℝ => |time i.2-time p|^(2/3:ℝ)) l (𝓝 0) := by
    have ha : ContinuousAt (fun q => |time q-time p|^(2/3:ℝ)) p :=
      ((((time_continuous.sub continuous_const).abs).rpow_const (fun _ =>
        .inr (by norm_num : (0:ℝ) ≤ 2/3)))).continuousAt
    have hu := ha.tendsto.comp (tendsto_snd (f:= (atTop : Filter ℕ)))
    simpa only [l,Function.comp_def,sub_self,abs_zero,Real.zero_rpow (by norm_num : (2/3:ℝ)≠0)] using hu
  have hm := (((moment_mass_limit hG hv).const_mul 2).comp (tendsto_fst (g:=𝓝 p))).mul hs
  rw [mul_zero] at hm
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hm
  filter_upwards [tendsto_fst.eventually hG] with i hi
  exact response_modulus hi.1 hi.2 _ _

private lemma quotient_flat {p : ℝ} (hp : p ≠ 0) : FlatAt G p := by
  have ht := ((tendsto_snd (f:= (atTop : Filter ℕ)) (g:=𝓝 p)).pow 2).inv₀ (pow_ne_zero 2 hp)
  have hu := ((response_flat hG hv p).mul ht.abs).add
    (((ht.sub_const (p^2)⁻¹).abs).const_mul 2)
  rw [sub_self,abs_zero,zero_mul,mul_zero,zero_add] at hu
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hu
  filter_upwards [hG.prod_mk (eventually_ne_nhds hp)] with i hi
  exact away_bound _ hp hi.2 (response_abs hi.1.1.even hi.1.2 p)

variable (hg : Quotient g) (hc : Continuous (response g))
include hg hc

private theorem away_of_covariance {p : ℝ} (hp : p ≠ 0) :
    Tendsto (fun d => G d p) atTop (𝓝 (g p)) :=
  (quotient_flat hG hv hp).pointwise hg.integrable
    (continuous_away hc hp)
    (hG.mono fun _ hd => hd.1.integrable)
    (fun r hr => interval_limit hg (hG.mono fun _ hd => hd.1)
      hv (by linarith))

theorem response_limit_of_covariance (p : ℝ) :
    Tendsto (fun d => response (G d) p) atTop (𝓝 (response g p)) := by
  by_cases hp : p = 0
  · simp [hp,response]
  exact tendsto_const_nhds.sub ((away_of_covariance hG hv hg hc hp).const_mul (p^2))

theorem characteristic_of_covariance (t : ℝ) :
    Tendsto (fun d => charFun (P d : Measure ℝ) t) atTop (𝓝 (frequencyResponse g t : ℂ)) := by
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (response_limit_of_covariance hG hv hg hc (|t|^(2/3:ℝ)))).congr' ?_
  filter_upwards [hG] with d hd
  rw [hd.2]
  rfl

/-- A separate construction of the limiting frequency law is unnecessary.
Its characteristic function is fixed by the spatial covariance. -/
theorem converges_of_covariance : ∃ μ, Converges G P g μ := by
  have ht : Continuous (fun t => (frequencyResponse g t : ℂ)) :=
    Complex.continuous_ofReal.comp (hc.comp
      (continuous_abs.rpow_const (fun _ => .inr (by norm_num : (0:ℝ) ≤ 2/3))))
  obtain ⟨μ,hμ⟩ := Frequency.law_of_characteristic ht.continuousAt
    (characteristic_of_covariance hG hv hg hc)
  exact ⟨μ,hg,hμ,hG,hv⟩

end

namespace Converges

variable (h : Converges G P g μ)
include h

theorem moment :
    Tendsto (fun d => freqMoment (P d) (2/3)) atTop (𝓝 (freqMoment μ (2/3))) :=
  moment_limit h.target h.law h.sequence h.covariance

theorem away {p : ℝ} (hp : p ≠ 0) :
    Tendsto (fun d => G d p) atTop (𝓝 (g p)) :=
  away_of_covariance h.sequence h.covariance h.target
    (continuous_response h.target.even h.law) hp

theorem response_limit (p : ℝ) :
    Tendsto (fun d => response (G d) p) atTop (𝓝 (response g p)) :=
  response_limit_of_covariance h.sequence h.covariance h.target
    (continuous_response h.target.even h.law) p

theorem fourier : TendstoLocallyUniformly (fun d => response (G d)) (response g) atTop :=
  local_of_flat (response_flat h.sequence h.covariance)
    (continuous_response h.target.even h.law) h.response_limit

theorem weak : Tendsto P atTop (𝓝 μ) := by
  apply Frequency.tendsto_of_characteristic
  intro t
  rw [h.law]
  exact characteristic_of_covariance h.sequence h.covariance h.target
    (continuous_response h.target.even h.law) t

end Converges

end Kpz.Profile.UniformColour
