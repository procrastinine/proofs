import Kpz.ThermalTransport.ProfileRate
import Kpz.Profile.CurrentProfile
import Kpz.Profile.WaveFrequencyFraction

/-!
# Spectra from a uniform estimate for the variance

The uniform estimate for the variance determines the current spectrum at small frequencies and the
charge spectrum at small momenta. The mass of a frequency interval of the current has the exponent
two thirds, and at small momenta its coefficient is a multiple of `G 0`. On the scale `|k|^(3/2)` of the
frequency the cosine transform of the charge spectrum converges to the characteristic function that is
given by `G`. The absolute moments of an order below `4/3` converge with a power of the momentum as the
rate.
-/

noncomputable section

open MeasureTheory Real Filter Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace Kpz.ThermalTransport
open Kpz.Fibre Kpz.Transport Kpz.Profile Kpz.ZeroMomentum
open Kpz.Setting (integral_cos_eq_re_charFun)

lemma fejer_kernel (t ω : ℝ) : fejer t ω = kernT t ω := by
  by_cases hω : ω = 0
  · rw [hω,fejer_zero,kernT,ite_eq_left rfl]
  · rw [fejer_of_ne hω,kernT,ite_eq_right hω]

lemma Spectrum.variance_kernel (X : Spectrum) (k t : ℝ) :
    X.variance k t = ∫ ω, kernT t ω ∂X.I k := by
  unfold variance; simp only [fejer_kernel]

variable {X : Spectrum} {Y : Correlation} {G : ℝ → ℝ} {A L : ℝ}

/-- The transforms of the current spectra have the profile `G`. The exponent of the rate can be
chosen as small as desired. -/
lemma Spectrum.HasRate.current (h : X.HasRate G) (hG : ∀ p, |G p| ≤ A) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ B : ℝ, δ ≤ δ₀ ∧ Optical.CurrentProfile X.I G δ B := by
  obtain ⟨η,K,hη,hK,h⟩ := h
  obtain ⟨M,hM,hX⟩ := X.currentBound
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop (1:ℝ)))
  obtain ⟨ε,hε⟩ : ∃ ε, ε = min η (3*δ₀) := ⟨_,rfl⟩
  have hε₀ : 0 < ε := by rw [hε]; positivity
  have hε₁ : ε ≤ η := by rw [hε]; exact min_le_left _ _
  have hε₂ : ε ≤ 3*δ₀ := by rw [hε]; exact min_le_right _ _
  refine ⟨_,_,?_,Optical.CurrentProfile.of_variance (I := X.I) (G := G) (N₀ := max N₀ 1) hε₀ hK
    ((abs_nonneg _).trans (hG 0)) hM.le (le_max_right _ _) hG (fun k t => ?_)
    fun N hN p hp => ?_⟩
  · exact (min_le_left _ _).trans (by linarith)
  · rw [← X.variance_kernel,abs_of_nonneg (X.variance_nonneg k t)]
    refine (integral_mono (X.fejer_integrable k t) (integrable_const (t^2))
      (fejer_le_sq t)).trans ?_
    rw [integral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hX k) (sq_nonneg t)
  · obtain ⟨h₁,h₂⟩ := hN₀ N ((le_max_left _ _).trans hN)
    rw [← X.variance_kernel]
    exact (h₁ p hp).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le h₂ (neg_le_neg hε₁)) hK.le)

/-- **The current spectrum at small frequencies.** The mass of the interval `[-v,v]` is at most of
the order `v^(2/3)`, uniformly in the momentum. When the momentum is small on the scale `v^(2/3)`,
the coefficient is determined by `G 0`, and the error is a power. -/
theorem Spectrum.HasRate.interval (h : X.HasRate G) (hG : ∀ p, |G p| ≤ A) (hg : 0 < G 0)
    (hol : ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ L > 0, ∀ p y : ℝ, |G p-G y| ≤ L*|p-y|^θ) :
    (∃ C : ℝ, 0 < C ∧ ∀ k v : ℝ, 0 < v → |k| ≤ π → X.currentMass k v ≤ C*v^(2/3:ℝ)) ∧
    ∃ D η : ℝ, 0 < D ∧ 0 < η ∧ η ≤ 1/3 ∧ ∀ k v : ℝ, 0 < v → |k| ≤ π →
      |v^(-2/3:ℝ)*X.currentMass k v - 3*Optical.coefficient G| ≤
        D*(v^η + (|k|/v^(2/3:ℝ))^η) := by
  obtain ⟨δ,B,_,hc⟩ := h.current hG one_pos
  obtain ⟨M,_,hX⟩ := X.currentBound
  obtain ⟨C,hC,hu⟩ := hc.upper hG hX
  obtain ⟨L,hL,hl⟩ := hol δ hc.delta_pos (by linarith [hc.delta_le])
  obtain ⟨D,η,hD,hη,hη',hi⟩ := hc.interval hg hL.le hl hC
  refine ⟨⟨C,hC,fun k v hv hk => ?_⟩,D,η,hD,hη,hη',
    fun k v hv hk => hi k (fun v hv => hu k v hv hk) v hv⟩
  have h₁ := hu k v hv hk
  rwa [show (-2/3:ℝ) = -(2/3:ℝ) by ring,Real.rpow_neg hv.le,← div_eq_inv_mul,
    div_le_iff₀ (by positivity)] at h₁

/-- **The tail of the charge spectrum.** The mass of the frequencies above `v` is `v^(-4/3)` times
the square of the momentum factor, with a coefficient that is determined by `G 0`. -/
theorem Spectrum.HasRate.tail (h : X.HasRate G) (hG : ∀ p, |G p| ≤ A) (hg : 0 < G 0)
    (hol : ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ L > 0, ∀ p y : ℝ, |G p-G y| ≤ L*|p-y|^θ) :
    ∃ D η : ℝ, 0 < D ∧ 0 < η ∧ ∀ k v : ℝ, 0 < v → |k| ≤ π →
      |v^(4/3:ℝ)*Frequency.tail (X.S k) v - Dk k^2*(3*Optical.coefficient G)/2| ≤
        D*Dk k^2*(v^η + (|k|/v^(2/3:ℝ))^η) := by
  obtain ⟨_,D,η,hD,hη,hη',h⟩ := h.interval hG hg hol
  refine ⟨3*D,η,by positivity,hη,fun k v hv hk => ?_⟩
  exact Optical.tail_of_ward (sq_nonneg _)
    (fun r => Kpz.setIntegral_sq_of_ward (X.ward k) _ measurableSet_Icc) hD.le hη hη'
    (abs_nonneg k) (fun v hv => h k v hv hk) hv

/-- At the time `t/|k|^(3/2)` the change of the charge spectrum at the momentum `k` is close to the
one of the limiting law. The error is a power of the momentum. -/
lemma Spectrum.HasRate.frequency (h : X.HasRate G) (hG : ∀ p, |G p| ≤ A) (he : Function.Even G)
    (hG₂ : ∀ p, p^2*|G p| ≤ 2) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ 0 < C ∧ ∀ k t : ℝ, 0 < |k| → |k| ≤ 1 → 0 < t →
      |X.departure k (t/|k|^(3/2:ℝ)) - (1 - frequencyResponse G t)| ≤
        C*|k|^(3/2*δ)*t^(4/3-δ) := by
  obtain ⟨δ,B,hδ,hc⟩ := h.current hG hδ₀
  have hδ₁ := hc.delta_pos
  have hδ₂ := hc.delta_le
  have hB := hc.const_pos
  have hA : 0 ≤ A := (abs_nonneg _).trans (hG 0)
  refine ⟨δ,B+(2+A),hδ₁,hδ,by positivity,fun k t hk hk₁ ht => ?_⟩
  obtain ⟨v,hv⟩ : ∃ v, v = |k|^(3/2:ℝ) := ⟨_,rfl⟩
  have hv₀ : 0 < v := by rw [hv]; positivity
  have hv₁ : v^(2/3:ℝ) = |k| := by rw [hv,← Real.rpow_mul (abs_nonneg k)]; norm_num
  have hv₂ : v^(4/3:ℝ) = k^2 := by
    rw [show (4/3:ℝ) = 2/3*(2:ℕ) by norm_num,Real.rpow_mul_natCast hv₀.le,hv₁,sq_abs]
  have hv₃ : v^δ = |k|^(3/2*δ) := by rw [hv,← Real.rpow_mul (abs_nonneg k)]
  have hk₂ : 0 < k^2 := by rw [← sq_abs]; positivity
  rw [← hv]
  have h₁ := hc.transform k v hv₀ (hk₁.trans (by linarith [pi_gt_three])) t
  rw [Optical.scaled_kernel hv₀,← X.variance_kernel,hv₂,hv₁,hv₃,abs_of_pos ht] at h₁
  have h₂ : G (k/|k| *t^(2/3:ℝ)) = G (t^(2/3:ℝ)) := by
    rcases lt_or_gt_of_ne (abs_pos.mp hk) with h₃ | h₃
    · rw [abs_of_neg h₃,div_neg,div_self h₃.ne,neg_one_mul,he]
    · rw [abs_of_pos h₃,div_self h₃.ne',one_mul]
  rw [h₂] at h₁
  obtain ⟨g,hg⟩ : ∃ g, g = t^(4/3:ℝ)*G (t^(2/3:ℝ)) := ⟨_,rfl⟩
  have hsq : (t^(2/3:ℝ))^2 = t^(4/3:ℝ) := by
    rw [← Real.rpow_mul_natCast ht.le]; norm_num
  have h₃ : 1 - frequencyResponse G t = g := by
    rw [frequencyResponse,Kpz.Profile.response,abs_of_pos ht,hg,hsq]; ring
  have hp : 0 < t^(4/3-δ) := by positivity
  have hg₁ : |g| ≤ (2+A)*t^(4/3-δ) := by
    rcases le_total t 1 with h₄ | h₄
    · rw [hg,abs_mul,abs_of_pos (by positivity : 0 < t^(4/3:ℝ))]
      have h₅ : t^(4/3:ℝ) ≤ t^(4/3-δ) := Real.rpow_le_rpow_of_exponent_ge ht h₄ (by linarith)
      calc _ ≤ t^(4/3-δ)*A := mul_le_mul h₅ (hG _) (abs_nonneg _) hp.le
        _ ≤ _ := by linarith [mul_comm A (t^(4/3-δ))]
    · have h₅ := hG₂ (t^(2/3:ℝ))
      rw [hsq] at h₅
      have h₆ : 1 ≤ t^(4/3-δ) := Real.one_le_rpow h₄ (by linarith)
      rw [hg,abs_mul,abs_of_pos (by positivity : 0 < t^(4/3:ℝ))]
      calc _ ≤ 2 := h₅
        _ ≤ (2+A)*1 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h₆ (by positivity)
  have hD₁ := Dk_sq_le k
  have hD₂ := dispersion_error k
  obtain ⟨D,hD⟩ : ∃ D, D = Dk k^2/k^2 := ⟨_,rfl⟩
  have hD₀ : 0 ≤ D := by rw [hD]; positivity
  have hD₃ : D ≤ 1 := by rw [hD]; exact div_le_one_of_le₀ hD₁ hk₂.le
  have hD₄ : |D-1| ≤ |k|^(3/2*δ) := by
    have h₄ : 1-D ≤ k^2 := by
      rw [hD,sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ hk₂]
      linarith [show (1-k^2)*k^2 = k^2-k^4 by ring]
    rw [abs_sub_comm,abs_of_nonneg (by linarith)]
    refine h₄.trans ?_
    rw [← sq_abs,← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hk hk₁ (by linarith)
  obtain ⟨V,hV⟩ : ∃ V, V = k^2*X.variance k (t/v) := ⟨_,rfl⟩
  rw [← hV,mul_assoc 2,← hg] at h₁
  have h₄ : X.departure k (t/v) = D/2*V := by
    have hk₀ : k ≠ 0 := abs_pos.mp hk
    rw [X.departure_variance,hD,hV]; field_simp
  rw [h₄,h₃,show D/2*V - g = D/2*(V-2*g) + (D-1)*g by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ D/2)]
  have h₅ : D/2*|V-2*g| ≤ 1*(B*|k|^(3/2*δ)*t^(4/3-δ)) :=
    mul_le_mul (by linarith) h₁ (abs_nonneg _) zero_le_one
  have h₆ : |D-1| *|g| ≤ |k|^(3/2*δ)*((2+A)*t^(4/3-δ)) :=
    mul_le_mul hD₄ hg₁ (abs_nonneg _) (by positivity)
  linarith [show (B+(2+A))*|k|^(3/2*δ)*t^(4/3-δ) =
    1*(B*|k|^(3/2*δ)*t^(4/3-δ)) + |k|^(3/2*δ)*((2+A)*t^(4/3-δ)) by ring]

/-- **The absolute frequency moments below the order `4/3`.** Here `P` is the law whose
characteristic function is given by `G`. -/
theorem Spectrum.HasRate.frequency_moment (h : X.HasRate G) (hG : ∀ p, |G p| ≤ A)
    (he : Function.Even G) (hG₂ : ∀ p, p^2*|G p| ≤ 2) {P : ProbabilityMeasure ℝ}
    (hP : FrequencyLaw G P) {r : ℝ} (hr : 0 < r) (hr' : r < 4/3) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℝ, 0 < |k| → |k| ≤ 1 →
      |freqMoment (X.S k) r/|k|^(3*r/2) - freqMoment (P : Measure ℝ) r| ≤ C*|k|^η := by
  have hr₂ : r < 2 := by linarith
  have hn := momentNormalizer_pos hr hr₂
  obtain ⟨δ,C,hδ,hδ₀,hC,hf⟩ := h.frequency hG he hG₂ (show 0 < (4/3-r)/2 by linarith)
  obtain ⟨M,hM⟩ := X.spinBound
  have hM₀ : 0 ≤ M := measureReal_nonneg.trans (hM 0)
  have hA : 0 ≤ A := (abs_nonneg _).trans (hG 0)
  have ha : r < 4/3-δ := by linarith
  have ha' := sub_pos.mpr ha
  -- the limiting law
  have hchar (t : ℝ) : (charFun (P : Measure ℝ) t).re = frequencyResponse G t := by
    rw [hP t,Complex.ofReal_re]
  have hPi : IntegrableOn (fun t => (1-(charFun (P : Measure ℝ) t).re)*weight r t) (Ioi 0) := by
    refine (Frequency.weighted_power (f := fun t => 1-(charFun (P : Measure ℝ) t).re)
      (by fun_prop) zero_lt_one hr hr' (A := A) (B := 2) (fun t ht => ?_) fun t _ => ?_).1
    · rw [hchar,frequencyResponse,Kpz.Profile.response,abs_of_pos ht,sub_sub_cancel,abs_mul,
        abs_of_nonneg (sq_nonneg _),← Real.rpow_mul_natCast ht.le,
        show (2/3:ℝ)*((2:ℕ):ℝ) = 4/3 by norm_num,mul_comm]
      exact mul_le_mul_of_nonneg_right (hG _) (by positivity)
    · exact (abs_sub _ _).trans (by linarith [Frequency.char_bound P t,abs_one (α := ℝ)])
  have hPm := (Frequency.cosine_moment hr hr₂ hPi).2
  refine ⟨(C/(4/3-δ-r) + (2*M+2)/r)/momentNormalizer r,3/2*δ*(r/(4/3-δ)),by positivity,
    by have := hr.trans ha; positivity,fun k hk hk₁ => ?_⟩
  obtain ⟨s,hs⟩ : ∃ s, s = |k|^(3/2:ℝ) := ⟨_,rfl⟩
  have hs₀ : 0 < s := by rw [hs]; positivity
  obtain ⟨hi,hm⟩ := absolute_moment_formula (X.S k) hr hr₂
    (Transport.integrable_freqMoment_le_two hr.le hr₂.le (X.spin_sq_integrable k))
  have h₁ := Correlation.weight_dilate hs₀ r (fun t => X.departure k t)
  have h₂ : IntegrableOn (fun t => X.departure k (t/s)*weight r t) (Ioi 0) := by
    have h₃ := (integrableOn_Ioi_comp_mul_left_iff
      (fun t => X.departure k t*weight r t) 0 (inv_pos.mpr hs₀)).mpr (by rw [mul_zero]; exact hi)
    refine (h₃.const_mul (s^(-1-r))).congr (ae_of_all _ fun t => ?_)
    simp only
    unfold weight
    rw [inv_mul_eq_div,abs_div,abs_of_pos hs₀,Real.div_rpow (abs_nonneg t) hs₀.le]
    field_simp
  have h₃ : (∫ t in Ioi 0, X.departure k (t/s)*weight r t) =
      momentNormalizer r*(freqMoment (X.S k) r/|k|^(3*r/2)) := by
    rw [h₁]
    have h₄ : s^(-r) = (|k|^(3*r/2))⁻¹ := by
      rw [hs,← Real.rpow_mul (abs_nonneg k),← Real.rpow_neg (abs_nonneg k)]; congr 1; ring
    rw [h₄]
    refine Eq.trans (congrArg ((|k|^(3*r/2))⁻¹*·) hm) ?_
    ring
  have hmeas : Measurable fun t => X.departure k (t/s) - (1-(charFun (P : Measure ℝ) t).re) := by
    have h₄ : Measurable fun t => X.departure k t := by
      have h₅ : (fun t => X.departure k t) = fun t => (X.S k).real univ - (charFun (X.S k) t).re := by
        funext t
        rw [Spectrum.departure,integral_sub (integrable_const _) (X.integrable_cos k t),
          integral_cos_eq_re_charFun,integral_const,smul_eq_mul,mul_one]
      rw [h₅]; fun_prop
    exact (h₄.comp (measurable_id.div_const s)).sub (by fun_prop)
  obtain ⟨_,h₅⟩ := Frequency.weighted_rate (h := |k|^(3/2*δ)) (B := 2*M+2) hmeas (by positivity) hr ha
    (fun t ht => by rw [hchar,hs]; exact hf k t hk hk₁ ht) (fun t _ => by
      have h₆ : |X.departure k (t/s)| ≤ 2*M := by
        rw [abs_of_nonneg (X.departure_nonneg _ _)]
        refine (integral_mono_of_nonneg (g := fun _ => (2:ℝ)) (ae_of_all _ fun ω =>
          sub_nonneg.mpr (cos_le_one _)) (integrable_const _) (ae_of_all _ fun ω => ?_)).trans ?_
        · change 1 - cos (ω*(t/s)) ≤ 2; linarith [neg_one_le_cos (ω*(t/s))]
        · rw [integral_const,smul_eq_mul]; linarith [hM k]
      have h₇ := Frequency.char_bound P t
      have h₈ : |1-(charFun (P : Measure ℝ) t).re| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [abs_one (α := ℝ)])
      exact (abs_sub _ _).trans (add_le_add h₆ h₈))
  have h₆ : (∫ t in Ioi 0, (X.departure k (t/s) - (1-(charFun (P : Measure ℝ) t).re))*weight r t) =
      momentNormalizer r*(freqMoment (X.S k) r/|k|^(3*r/2) - freqMoment (P : Measure ℝ) r) := by
    rw [mul_sub,← h₃,← hPm,← integral_sub h₂ hPi]
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  rw [h₆,abs_mul,abs_of_pos hn,← Real.rpow_mul (abs_nonneg k)] at h₅
  rw [div_mul_eq_mul_div,le_div_iff₀ hn,mul_comm]
  exact h₅

/-- Finite measures whose masses tend to one and whose characteristic functions converge to the one of
a probability law converge weakly to this law. -/
lemma law_of_transform {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {μ : ι → Measure ℝ}
    [∀ i, IsFiniteMeasure (μ i)] {P : ProbabilityMeasure ℝ} (hm : Tendsto (fun i => (μ i).real univ) l (𝓝 1))
    (h : ∀ t, Tendsto (fun i => charFun (μ i) t) l (𝓝 (charFun (P : Measure ℝ) t))) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun i => ∫ x, f x ∂μ i) l (𝓝 (∫ x, f x ∂(P : Measure ℝ))) := by
  let E : ι → FiniteMeasure ℝ := fun i => ⟨μ i,inferInstance⟩
  have hE (i : ι) : ((E i).mass : ℝ) = (μ i).real univ := rfl
  have hpos : ∀ᶠ i in l, 0 < (μ i).real univ := hm.eventually (lt_mem_nhds one_pos)
  have hnorm (i : ι) (hi : 0 < (μ i).real univ) : ((E i).normalize : Measure ℝ) =
      ((E i).mass)⁻¹ • μ i := by
    refine FiniteMeasure.toMeasure_normalize_eq_of_ne_zero _ fun h₀ => ?_
    have h₁ := hE i
    rw [h₀,FiniteMeasure.zero_mass,NNReal.coe_zero] at h₁
    linarith
  have hlim : Tendsto (fun i => (E i).normalize) l (𝓝 P) := by
    refine Frequency.tendsto_of_characteristic fun t => ?_
    have h₂ := ((Complex.continuous_ofReal.tendsto _).comp (hm.inv₀ one_ne_zero)).mul (h t)
    rw [inv_one,Complex.ofReal_one,one_mul] at h₂
    refine h₂.congr' ?_
    filter_upwards [hpos] with i hi
    have h₃ : charFun ((E i).normalize : Measure ℝ) t =
        ((((μ i).real univ)⁻¹ : ℝ) : ℂ)*charFun (μ i) t := by
      rw [hnorm i hi,charFun_apply_real,integral_smul_nnreal_measure,← charFun_apply_real,
        NNReal.smul_def,NNReal.coe_inv,hE,Complex.real_smul]
    exact h₃.symm
  have h₂ := hm.mul ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) f)
  rw [one_mul] at h₂
  refine h₂.congr' ?_
  filter_upwards [hpos] with i hi
  rw [hnorm i hi,integral_smul_nnreal_measure,NNReal.smul_def,NNReal.coe_inv,hE,smul_eq_mul,
    mul_inv_cancel_left₀ hi.ne']

/-- The cosine transform at the time `t/|k|^(3/2)` when the mass of the charge spectrum tends to
one. -/
lemma Spectrum.HasRate.frequency_cosine (h : X.HasRate G)
    (hm : Tendsto (fun k => (X.S k).real univ) (𝓝[≠] 0) (𝓝 1))
    (hG : ∀ p, |G p| ≤ A) (he : Function.Even G) (hG₂ : ∀ p, p^2*|G p| ≤ 2) (t : ℝ) :
    Tendsto (fun k => ∫ ω, cos (ω*(t/|k|^(3/2:ℝ))) ∂X.S k) (𝓝[≠] 0)
      (𝓝 (frequencyResponse G t)) := by
  obtain ⟨δ,C,hδ,hδ',hC,hr⟩ := h.frequency hG he hG₂ one_pos
  have h₁ (k t : ℝ) : (∫ ω, cos (ω*t) ∂X.S k) = (X.S k).real univ - X.departure k t := by
    rw [Spectrum.departure,integral_sub (integrable_const _) (X.integrable_cos k t),
      integral_const,smul_eq_mul,mul_one]
    ring
  have h₂ (t : ℝ) (ht : 0 < t) : Tendsto (fun k => X.departure k (t/|k|^(3/2:ℝ))) (𝓝[≠] 0)
      (𝓝 (1 - frequencyResponse G t)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h₃ : Tendsto (fun k : ℝ => C*|k|^(3/2*δ)*t^(4/3-δ)) (𝓝[≠] 0) (𝓝 0) := by
      have h₄ : Continuous fun k : ℝ => C*|k|^(3/2*δ)*t^(4/3-δ) :=
        (continuous_const.mul (continuous_abs.rpow_const fun _ =>
          Or.inr (by positivity))).mul continuous_const
      have h₅ := (h₄.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rwa [abs_zero,Real.zero_rpow (by positivity),mul_zero,zero_mul] at h₅
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h₃
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0:ℝ) one_pos)] with k hk hk'
    rw [Metric.mem_ball,dist_zero_right] at hk'
    exact hr k t (abs_pos.mpr hk) hk'.le ht
  have h₆ (t : ℝ) (ht : 0 < t) : Tendsto (fun k => ∫ ω, cos (ω*(t/|k|^(3/2:ℝ))) ∂X.S k) (𝓝[≠] 0)
      (𝓝 (frequencyResponse G t)) := by
    simp only [h₁]
    have := hm.sub (h₂ t ht)
    rwa [sub_sub_cancel] at this
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have h₇ := h₆ (-t) (by linarith)
    have h₈ : frequencyResponse G (-t) = frequencyResponse G t := by
      rw [frequencyResponse,frequencyResponse,abs_neg]
    rw [h₈] at h₇
    refine h₇.congr fun k => integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    rw [neg_div,mul_neg,cos_neg]
  · have h₇ : frequencyResponse G t = 1 := by
      rw [ht,frequencyResponse,Kpz.Profile.response,abs_zero,Real.zero_rpow (by norm_num)]; ring
    rw [h₇]
    refine hm.congr fun k => ?_
    rw [ht]
    simp only [zero_div,mul_zero,cos_zero,integral_const,smul_eq_mul,mul_one]
  · exact h₆ t ht

end Kpz.ThermalTransport
