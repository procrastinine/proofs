import Kpz.ThermalTransport.SmoothTest
import Kpz.Profile.ScatterOpticalJointLimit
import Kpz.Profile.WaveFrequencyBand
import Kpz.Profile.WaveFrequencyEndpoint
import Kpz.Profile.WaveFrequencyHigh

/-!
# Limits of the current spectrum on the scale of the profile

Suppose that the variance of a current spectrum has the profile `G` with a uniform rate, and that its
asymmetry grows more slowly than the variance. On the scale `v` of the frequency and `v^(2/3)` of the
momentum the spectrum then converges to the measures `joint G P κ`. The spectrum itself need not be
symmetric in the frequency. For smooth tests the error is a power of `v` (`joint_rate`), and
continuous tests converge along every path of momenta and frequencies (`joint_limit`).
-/

noncomputable section

open MeasureTheory Real Filter Set
open scoped Topology

namespace Kpz.ThermalTransport
open Kpz.Fibre Kpz.Transport Kpz.Profile Kpz.Profile.Optical Kpz.ZeroMomentum

/-- The asymmetry of the current spectrum and the sine transform of the charge spectrum grow more
slowly than the order `4/3` of the variance, uniformly in the momentum. The sine transform is also
bounded by the square of the momentum factor. -/
def Spectrum.HasSine (X : Spectrum) : Prop :=
  ∃ ν K : ℝ, 1 ≤ ν ∧ ν < 4/3 ∧ 0 < K ∧ ∀ k t : ℝ, |k| ≤ π → 1 ≤ t →
    |X.asymmetry k t| ≤ K*t^ν ∧ |∫ ω, sin (ω*t) ∂X.S k| ≤ K*Dk k^2*t^ν

lemma oddKernel_scale {v : ℝ} (hv : 0 < v) (t ω : ℝ) :
    oddKernel t (ω/v) = v^2*oddKernel (t/v) ω := by
  rcases eq_or_ne ω 0 with rfl | hω
  · simp
  · have h₁ := oddKernel_mul (t/v) ω
    have h₂ := oddKernel_mul t (ω/v)
    rw [show ω/v*t = ω*(t/v) by ring,← h₁] at h₂
    obtain ⟨x,hx⟩ : ∃ x, x = oddKernel t (ω/v) := ⟨_,rfl⟩
    obtain ⟨y,hy⟩ : ∃ y, y = oddKernel (t/v) ω := ⟨_,rfl⟩
    rw [← hx,← hy] at h₂ ⊢
    have h₃ : ω^2*x = ω^2*(v^2*y) := by
      have h₄ : ω^2*x = v^2*((ω/v)^2*x) := by field_simp
      rw [h₄,h₂]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hω) h₃

lemma scaled_odd {v : ℝ} (hv : 0 < v) (μ : Measure ℝ) (t : ℝ) :
    ∫ y, oddKernel t y ∂rescaled μ v = v^(4/3:ℝ)*∫ ω, oddKernel (t/v) ω ∂μ := by
  rw [rescaled_integral hv _ (oddKernel_continuous t).measurable]
  simp_rw [oddKernel_scale hv,integral_const_mul,← mul_assoc]
  rw [← Real.rpow_natCast v 2,← Real.rpow_add hv]
  norm_num

variable {X : Spectrum} {G : ℝ → ℝ} {A : ℝ} {P : ProbabilityMeasure ℝ}

/-- The asymmetry on the scale `v` of the frequency is a power of `v`. -/
lemma Spectrum.HasSine.scaled (h : X.HasSine) : ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧
    ∀ k v : ℝ, 0 < v → v ≤ 1 → |k| ≤ π → ∀ t : ℝ,
      |∫ y, oddKernel t y ∂rescaled (X.I k) v| ≤ D*v^δ*(1+t^2) := by
  obtain ⟨ν,K,hν,hν',hK,h⟩ := h
  obtain ⟨M,hM,hb⟩ := X.asymmetry_bounded
  refine ⟨4/3-ν,M+K,by linarith,by positivity,fun k v hv hv' hk t => ?_⟩
  have hodd (s : ℝ) : |X.asymmetry k (-s)| = |X.asymmetry k s| := by
    unfold Spectrum.asymmetry
    simp only [oddKernel_time]
    rw [integral_neg,abs_neg]
  have habs : |X.asymmetry k (t/v)| = |X.asymmetry k (|t|/v)| := by
    rcases abs_cases t with ⟨h₁,_⟩ | ⟨h₁,_⟩
    · rw [h₁]
    · rw [h₁,neg_div,hodd]
  rw [scaled_odd hv,abs_mul,abs_of_pos (by positivity : 0 < v^(4/3:ℝ))]
  change _*|X.asymmetry k (t/v)| ≤ _
  rw [habs]
  have hδ : v^(4/3:ℝ) ≤ v^(4/3-ν) := Real.rpow_le_rpow_of_exponent_ge hv hv' (by linarith)
  have hp : 0 < v^(4/3-ν) := by positivity
  have h₀ : 0 < v^(4/3:ℝ) := by positivity
  rcases le_total (|t|/v) 1 with h₁ | h₁
  · have h₂ : |X.asymmetry k (|t|/v)| ≤ M := by
      refine (hb k _).trans (mul_le_of_le_one_left hM (pow_le_one₀ (by positivity) h₁))
    calc _ ≤ v^(4/3-ν)*M := mul_le_mul hδ h₂ (abs_nonneg _) hp.le
      _ ≤ (M+K)*v^(4/3-ν)*1 := by rw [mul_one,mul_comm]; gcongr; linarith
      _ ≤ _ := by gcongr; linarith [sq_nonneg t]
  · have h₂ := (h k _ hk h₁).1
    have h₃ : v^(4/3:ℝ)*(K*(|t|/v)^ν) = K*v^(4/3-ν)*|t|^ν := by
      rw [Real.div_rpow (abs_nonneg t) hv.le,Real.rpow_sub hv]; field_simp
    have h₄ : |t|^ν ≤ 1+t^2 := rpow_quadratic (by linarith) (by linarith) t
    calc _ ≤ v^(4/3:ℝ)*(K*(|t|/v)^ν) := mul_le_mul_of_nonneg_left h₂ h₀.le
      _ = _ := h₃
      _ ≤ K*v^(4/3-ν)*(1+t^2) := by gcongr
      _ ≤ _ := by gcongr; linarith

instance joint_sfinite (G : ℝ → ℝ) (P : ProbabilityMeasure ℝ) (κ : ℝ) : SFinite (joint G P κ) := by
  unfold joint
  split
  · unfold limitMeasure; infer_instance
  · infer_instance

lemma kernel_fejer (μ : Measure ℝ) (t : ℝ) : ∫ ω, kernT t ω ∂μ = ∫ ω, fejer t ω ∂μ :=
  integral_congr_ae (ae_of_all _ fun ω => (fejer_kernel t ω).symm)

/-- The variances of the rescaled current spectra and of the limiting measures, and the asymmetries
of the rescaled spectra. -/
theorem Spectrum.HasRate.joint_comparison (h : X.HasRate G) (hs : X.HasSine)
    (hG : ∀ p, |G p| ≤ A) (he : Function.Even G) (hg : 0 < G 0) (hP : FrequencyLaw G P) :
    ∃ B D δ : ℝ, 0 ≤ B ∧ 0 < D ∧ 0 < δ ∧ (∀ κ, TransformBound (joint G P κ) B) ∧
      ∀ k v : ℝ, 0 < v → v ≤ 1 → |k| ≤ π →
        (∀ t, |(∫ y, fejer t y ∂rescaled (X.I k) v) -
          ∫ y, fejer t y ∂joint G P (k/v^(2/3:ℝ))| ≤ D*v^δ*(1+t^2)) ∧
        ∀ t, |∫ y, oddKernel t y ∂rescaled (X.I k) v| ≤ D*v^δ*(1+t^2) := by
  obtain ⟨δ₁,D₁,_,hc⟩ := h.current hG one_pos
  obtain ⟨δ₂,D₂,hδ₂,hD₂,ho⟩ := hs.scaled
  have hδ₁ := hc.delta_pos
  have hδ₁' := hc.delta_le
  have hD₁ := hc.const_pos
  have hA : 0 ≤ A := (abs_nonneg _).trans (hG 0)
  refine ⟨2*A,D₁+D₂,min δ₁ δ₂,by positivity,by positivity,lt_min hδ₁ hδ₂,
    fun κ => joint_bound hP he hg (fun p => (le_abs_self _).trans (hG p)) κ,
    fun k v hv hv' hk => ⟨fun t => ?_,fun t => (ho k v hv hv' hk t).trans ?_⟩⟩
  · rw [← kernel_fejer,← kernel_fejer,(joint_kernel hP he hg _ t).2]
    refine (hc.transform k v hv hk t).trans ?_
    have h₁ : v^δ₁ ≤ v^(min δ₁ δ₂) :=
      Real.rpow_le_rpow_of_exponent_ge hv hv' (min_le_left _ _)
    have h₂ := rpow_quadratic (p := 4/3-δ₁) (by linarith) (by linarith) t
    calc _ ≤ D₁*v^(min δ₁ δ₂)*(1+t^2) := by gcongr
      _ ≤ _ := by gcongr; linarith
  · have h₁ : v^δ₂ ≤ v^(min δ₁ δ₂) :=
      Real.rpow_le_rpow_of_exponent_ge hv hv' (min_le_right _ _)
    calc _ ≤ D₂*v^(min δ₁ δ₂)*(1+t^2) := by gcongr
      _ ≤ _ := by gcongr; linarith

/-- **The current spectrum on the scale of the profile, for smooth tests.** The error relative to the
limiting measure at the actual rescaled momentum is a power of the frequency `v`, uniformly in the
momentum. -/
theorem Spectrum.HasRate.joint_rate (h : X.HasRate G) (hs : X.HasSine)
    (hG : ∀ p, |G p| ≤ A) (he : Function.Even G) (hg : 0 < G 0) (hP : FrequencyLaw G P) :
    ∃ η : ℝ, 0 < η ∧ ∀ {f : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∃ C : ℝ, 0 < C ∧ ∀ k v : ℝ, 0 < v → v ≤ 1 → |k| ≤ π →
        |v^(-2/3:ℝ)*(∫ ω, f (ω/v) ∂X.I k) - ∫ y, f y ∂joint G P (k/v^(2/3:ℝ))| ≤ C*v^η := by
  obtain ⟨B,D,δ,_,hD,hδ,hj,hc⟩ := h.joint_comparison hs hG he hg hP
  refine ⟨δ,hδ,fun {f} hf hfc => ?_⟩
  obtain ⟨C,hC,hcomp⟩ := smooth_comparison hf hfc
  refine ⟨C*D,by positivity,fun k v hv hv' hk => ?_⟩
  obtain ⟨h₁,h₂⟩ := hc k v hv hv' hk
  rw [← rescaled_integral hv f hf.continuous.measurable,mul_assoc]
  exact hcomp _ _ (a := 0) (hj _) (by positivity) h₁ fun t => by simpa using h₂ t

/-- **The joint limit of the current spectrum**, for continuous tests with compact support and for
every approach of the frequency to zero with a convergent rescaled momentum. -/
theorem Spectrum.HasRate.joint_limit (h : X.HasRate G) (hs : X.HasSine)
    (hG : ∀ p, |G p| ≤ A) (hG₀ : ∀ p, 0 ≤ G p) (hGc : Continuous G) (he : Function.Even G)
    (hg : 0 < G 0) (hP : FrequencyLaw G P) {ι : Type*} {l : Filter ι} {v k : ι → ℝ} {κ : ℝ}
    (hv : Tendsto v l (𝓝[>] 0)) (hk : Tendsto (fun i => k i/(v i)^(2/3:ℝ)) l (𝓝 κ))
    {f : ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (fun i => (v i)^(-2/3:ℝ)*(∫ ω, f (ω/v i) ∂X.I (k i))) l
      (𝓝 (∫ y, f y ∂joint G P κ)) := by
  obtain ⟨B,D,δ,hB,hD,hδ,hj,hc⟩ := h.joint_comparison hs hG he hg hP
  have hk' := (momentum_small hv hk).abs
  rw [abs_zero] at hk'
  have hsm (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in l, D*(v i)^δ ≤ ε := by
    have hh := (power_small hv hδ).const_mul D
    rw [mul_zero] at hh
    exact hh.eventually_le_const hε
  have hev := (eventually_small hv).and (hk'.eventually_le_const pi_pos)
  have hlim := continuous_comparison (μ := fun i => rescaled (X.I (k i)) (v i))
    (ν := fun _ => joint G P κ) hB (fun _ => 0) hf hfc (Eventually.of_forall fun _ => hj κ) (fun ε hε => by
      have ht := joint_continuous hP he hg (fun p => (le_abs_self _).trans (hG p)) hG₀ hGc κ
        (half_pos hε)
      filter_upwards [hev,hk.eventually ht,hsm _ (half_pos hε)] with i hi hi₁ hi₂ t
      have h₁ := (hc (k i) (v i) hi.1.1 hi.1.2 hi.2).1 t
      have h₂ := hi₁ t
      rw [kernel_fejer,kernel_fejer] at h₂
      refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)) fun ε hε => by
      filter_upwards [hev,hsm _ hε] with i hi hi₂ t
      rw [zero_mul,sub_zero]
      exact ((hc (k i) (v i) hi.1.1 hi.1.2 hi.2).2 t).trans
        (mul_le_mul_of_nonneg_right hi₂ (by positivity))
  refine (tendsto_sub_nhds_zero_iff.mp hlim).congr' ?_
  filter_upwards [eventually_small hv] with i hi
  exact rescaled_integral hi.1 f hf.measurable

/-- The sine transform at the time `t/|k|^(3/2)` tends to zero. -/
lemma Spectrum.HasSine.frequency_sine (h : X.HasSine) (t : ℝ) :
    Tendsto (fun k => ∫ ω, sin (ω*(t/|k|^(3/2:ℝ))) ∂X.S k) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨ν,K,hν,hν',hK,h⟩ := h
  have hpos (t : ℝ) (ht : 0 < t) :
      Tendsto (fun k => ∫ ω, sin (ω*(t/|k|^(3/2:ℝ))) ∂X.S k) (𝓝[≠] 0) (𝓝 0) := by
    have h₁ : Tendsto (fun k : ℝ => K*t^ν*|k|^(2-3/2*ν)) (𝓝[≠] 0) (𝓝 0) := by
      have h₂ : Continuous fun k : ℝ => K*t^ν*|k|^(2-3/2*ν) :=
        continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr (by linarith))
      have h₃ := (h₂.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rwa [abs_zero,Real.zero_rpow (by linarith),mul_zero] at h₃
    refine squeeze_zero_norm' ?_ h₁
    have h₄ : ∀ᶠ k : ℝ in 𝓝[≠] 0, |k| < min 1 (t^(2/3:ℝ)) := by
      refine mem_nhdsWithin_of_mem_nhds ?_
      have h₅ : Continuous fun k : ℝ => |k| := continuous_abs
      refine h₅.continuousAt.eventually (gt_mem_nhds ?_)
      change |(0:ℝ)| < _
      rw [abs_zero]; positivity
    filter_upwards [self_mem_nhdsWithin,h₄] with k hk hk'
    have hk₀ : 0 < |k| := abs_pos.mpr hk
    obtain ⟨hk₁,hk₂⟩ := lt_min_iff.mp hk'
    have hs : 0 < |k|^(3/2:ℝ) := by positivity
    have h₆ : 1 ≤ t/|k|^(3/2:ℝ) := by
      rw [one_le_div hs]
      have h₇ := Real.rpow_le_rpow hk₀.le hk₂.le (by norm_num : (0:ℝ) ≤ 3/2)
      rwa [← Real.rpow_mul ht.le,show (2/3:ℝ)*(3/2) = 1 by norm_num,Real.rpow_one] at h₇
    have h₇ := (h k _ (by linarith [pi_gt_three]) h₆).2
    rw [Real.norm_eq_abs]
    refine h₇.trans ?_
    have h₈ : (t/|k|^(3/2:ℝ))^ν = t^ν*|k|^(-(3/2*ν)) := by
      rw [Real.div_rpow ht.le hs.le,← Real.rpow_mul hk₀.le,Real.rpow_neg hk₀.le]; rfl
    have h₉ : |k|^(2-3/2*ν) = k^2*|k|^(-(3/2*ν)) := by
      rw [sub_eq_add_neg,Real.rpow_add hk₀,Real.rpow_two,sq_abs]
    rw [h₈,h₉]
    calc _ ≤ K*k^2*(t^ν*|k|^(-(3/2*ν))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Dk_sq_le k) hK.le) (by positivity)
      _ = _ := by ring
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have h₁ := (hpos (-t) (by linarith)).neg
    rw [neg_zero] at h₁
    refine h₁.congr fun k => ?_
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only
    rw [neg_div,mul_neg,sin_neg,neg_neg]
  · simp [ht]
  · exact hpos t ht

/-- **The limiting law of the frequencies, with their signs.** At the momentum `k` the frequency divided
by `|k|^(3/2)` converges in law to a random variable whose characteristic function is given by `G`. The
limit is symmetric, although the spectra need not be. -/
theorem Spectrum.HasRate.frequency_limit (h : X.HasRate G) (hs : X.HasSine)
    (hm : Tendsto (fun k => (X.S k).real univ) (𝓝[≠] 0) (𝓝 1))
    (hG : ∀ p, |G p| ≤ A) (he : Function.Even G) (hG₂ : ∀ p, p^2*|G p| ≤ 2)
    (hP : FrequencyLaw G P) (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun k => ∫ ω, f (ω/|k|^(3/2:ℝ)) ∂X.S k) (𝓝[≠] 0) (𝓝 (∫ y, f y ∂(P : Measure ℝ))) := by
  refine (law_of_transform (μ := fun k => (X.S k).map (·/|k|^(3/2:ℝ))) (P := P) ?_ (fun t => ?_)
    f).congr fun k => ?_
  · refine hm.congr fun k => ?_
    rw [map_measureReal_apply (by fun_prop) MeasurableSet.univ,preimage_univ]
  · have h₁ (k : ℝ) : charFun ((X.S k).map (·/|k|^(3/2:ℝ))) t =
        ((∫ ω, cos (ω*(t/|k|^(3/2:ℝ))) ∂X.S k : ℝ) : ℂ) +
          ((∫ ω, sin (ω*(t/|k|^(3/2:ℝ))) ∂X.S k : ℝ) : ℂ)*Complex.I := by
      have h₂ : charFun ((X.S k).map (·/|k|^(3/2:ℝ))) t = charFun (X.S k) (t/|k|^(3/2:ℝ)) := by
        simp only [div_eq_inv_mul]
        rw [charFun_map_mul]
      rw [h₂,Kpz.Setting.integral_cos_eq_re_charFun,integral_sin_eq_im_charFun,Complex.re_add_im]
    simp only [h₁]
    rw [hP t]
    have h₂ := ((Complex.continuous_ofReal.tendsto _).comp (h.frequency_cosine hm hG he hG₂ t)).add
      (((Complex.continuous_ofReal.tendsto _).comp (hs.frequency_sine t)).mul_const Complex.I)
    rwa [Complex.ofReal_zero,zero_mul,add_zero] at h₂
  · exact integral_map (by fun_prop) f.continuous.aestronglyMeasurable

/-- **The mass of a frequency band.** For a fixed ratio `a > 1` the mass of the frequencies between `v`
and `a v` is `v^(-4/3)` times the square of the momentum factor, with an explicit coefficient. -/
theorem Spectrum.HasRate.band (h : X.HasRate G) (hG : ∀ p, |G p| ≤ A) (hg : 0 < G 0)
    (hol : ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ L > 0, ∀ p y : ℝ, |G p-G y| ≤ L*|p-y|^θ) {a : ℝ} (ha : 1 < a) :
    0 < 3*Optical.coefficient G/2*(1-a^(-4/3:ℝ)) ∧ ∃ C η : ℝ, 0 < C ∧ 0 < η ∧
      ∀ k v : ℝ, 0 < v → |k| ≤ π →
        |v^(4/3:ℝ)*(X.S k).real {ω | v < |ω| ∧ |ω| ≤ a*v} -
          Dk k^2*(3*Optical.coefficient G/2*(1-a^(-4/3:ℝ)))| ≤
            C*Dk k^2*(v^η + (|k|/v^(2/3:ℝ))^η) := by
  obtain ⟨C,η,hC,hη,he⟩ := h.tail hG hg hol
  have ha' := zero_lt_one.trans ha
  have h₀ := coefficient_pos hg
  have h₁ := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg ha (by norm_num : (-4/3:ℝ) < 0))
  refine ⟨by positivity,C*(1+a^(-4/3:ℝ)*a^η),η,by positivity,hη,fun k v hv hk => ?_⟩
  exact Frequency.band_of_tail hη ha (fun v hv => by rw [← mul_div_assoc]; exact he k v hv hk)
    (sq_nonneg _) hC.le hv

/-- **Two-sided bounds on a frequency band.** For frequencies above a multiple of `|k|^(3/2)` and
below a constant, the mass of a band is bounded above and below by multiples of `Dk k²/v^(4/3)`. -/
theorem Spectrum.HasRate.band_bounds (h : X.HasRate G) (hG : ∀ p, |G p| ≤ A) (hg : 0 < G 0)
    (hol : ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ L > 0, ∀ p y : ℝ, |G p-G y| ≤ L*|p-y|^θ) {a : ℝ} (ha : 1 < a) :
    ∃ c C R r : ℝ, 0 < c ∧ 0 < C ∧ 1 ≤ R ∧ 0 < r ∧ r ≤ 1 ∧ ∀ k v : ℝ, 0 < v → |k| ≤ π →
      R*|k|^(3/2:ℝ) ≤ v → v ≤ r →
        c*Dk k^2 ≤ v^(4/3:ℝ)*(X.S k).real {ω | v < |ω| ∧ |ω| ≤ a*v} ∧
        v^(4/3:ℝ)*(X.S k).real {ω | v < |ω| ∧ |ω| ≤ a*v} ≤ C*Dk k^2 := by
  obtain ⟨hE,C,η,hC,hη,he⟩ := h.band hG hg hol ha
  obtain ⟨E,hE'⟩ : ∃ E, E = 3*Optical.coefficient G/2*(1-a^(-4/3:ℝ)) := ⟨_,rfl⟩
  rw [← hE'] at hE he
  obtain ⟨b,hb⟩ : ∃ b, b = min 1 (E/(4*C)) := ⟨_,rfl⟩
  have hb₀ : 0 < b := by rw [hb]; positivity
  have hb₁ : b ≤ 1 := by rw [hb]; exact min_le_left _ _
  have hb₂ : C*b ≤ E/4 := by
    have h₁ : b ≤ E/(4*C) := by rw [hb]; exact min_le_right _ _
    calc _ ≤ C*(E/(4*C)) := mul_le_mul_of_nonneg_left h₁ hC.le
      _ = _ := by field_simp
  have hr₁ : b^(1/η) ≤ 1 := Real.rpow_le_one hb₀.le hb₁ (by positivity)
  have hr₂ : (b^(1/η))^η = b := by
    rw [← Real.rpow_mul hb₀.le,one_div,inv_mul_cancel₀ hη.ne',Real.rpow_one]
  have hr₀ : 0 < b^(1/η) := by positivity
  refine ⟨E/2,3*E/2,(b^(1/η))⁻¹^(3/2:ℝ),b^(1/η),by positivity,by positivity,
    Real.one_le_rpow ((one_le_inv₀ hr₀).mpr hr₁) (by norm_num),hr₀,hr₁,fun k v hv hk h₁ h₂ => ?_⟩
  have h₃ : v^η ≤ b := by
    rw [← hr₂]; exact Real.rpow_le_rpow hv.le h₂ hη.le
  have h₄ : (|k|/v^(2/3:ℝ))^η ≤ b := by
    rw [← hr₂]
    refine Real.rpow_le_rpow (by positivity) ?_ hη.le
    have h₅ := Real.rpow_le_rpow (by positivity) h₁ (by norm_num : (0:ℝ) ≤ 2/3)
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (abs_nonneg k),show (3/2:ℝ)*(2/3) = 1 by norm_num,Real.rpow_one,
      Real.rpow_one,inv_mul_le_iff₀ hr₀] at h₅
    rwa [div_le_iff₀ (by positivity)]
  have h₅ : C*Dk k^2*(v^η+(|k|/v^(2/3:ℝ))^η) ≤ Dk k^2*(E/2) := by
    calc _ ≤ C*Dk k^2*(b+b) := by gcongr
      _ = Dk k^2*(2*(C*b)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have h₆ := abs_le.mp ((he k v hv hk).trans h₅)
  constructor <;> linarith [h₆.1,h₆.2]

/-- A positive part of the charge spectrum is on the scale `|k|^(3/2)`. -/
theorem Spectrum.HasRate.frequency_scale (h : X.HasRate G) (hG : ∀ p, |G p| ≤ A) (hg : 0 < G 0)
    (hol : ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ L > 0, ∀ p y : ℝ, |G p-G y| ≤ L*|p-y|^θ) :
    ∃ c C k₀ : ℝ, 0 < c ∧ c < C ∧ 0 < k₀ ∧ ∀ k : ℝ, 0 < |k| → |k| ≤ k₀ →
      c ≤ (X.S k).real {ω | c*|k|^(3/2:ℝ) ≤ |ω| ∧ |ω| ≤ C*|k|^(3/2:ℝ)} := by
  obtain ⟨c,C,R,r,hc,_,hR,hr,hr₁,hb⟩ := h.band_bounds hG hg hol one_lt_two
  have hR₀ : 0 < R := by linarith
  obtain ⟨e,he⟩ : ∃ e, e = min 1 (c*(4/π^2)/R^(4/3:ℝ)) := ⟨_,rfl⟩
  have he₀ : 0 < e := by rw [he]; positivity
  have he₁ : e ≤ 1 := by rw [he]; exact min_le_left _ _
  refine ⟨e,2*R,(r/R)^(2/3:ℝ),he₀,by linarith,by positivity,fun k hk hk' => ?_⟩
  have h₁ : R*|k|^(3/2:ℝ) ≤ r := by
    have h₂ := Real.rpow_le_rpow hk.le hk' (by norm_num : (0:ℝ) ≤ 3/2)
    rw [← Real.rpow_mul (by positivity),show (2/3:ℝ)*(3/2) = 1 by norm_num,Real.rpow_one,
      le_div_iff₀ hR₀] at h₂
    linarith
  have h₂ : |k| ≤ π := by
    refine hk'.trans ((Real.rpow_le_one (by positivity) ?_ (by norm_num)).trans
      (by linarith [pi_gt_three]))
    exact (div_le_one hR₀).mpr (hr₁.trans hR)
  have h₃ := (hb k (R*|k|^(3/2:ℝ)) (by positivity) h₂ le_rfl h₁).1
  have h₄ : (R*|k|^(3/2:ℝ))^(4/3:ℝ) = R^(4/3:ℝ)*k^2 := by
    rw [Real.mul_rpow hR₀.le (by positivity),← Real.rpow_mul hk.le,
      show (3/2:ℝ)*(4/3) = 2 by norm_num,Real.rpow_two,sq_abs]
  have h₅ : (4/π^2)*k^2 ≤ Dk k^2 := by
    have h₆ := pow_le_pow_left₀ (by positivity) (Dk_ge_abs_jordan h₂) 2
    rw [mul_pow,sq_abs,div_pow] at h₆
    linarith [h₆]
  have hk₂ : 0 < k^2 := by rw [← sq_abs]; positivity
  have h₆ : c*(4/π^2)/R^(4/3:ℝ) ≤
      (X.S k).real {ω | R*|k|^(3/2:ℝ) < |ω| ∧ |ω| ≤ 2*(R*|k|^(3/2:ℝ))} := by
    rw [h₄] at h₃
    rw [div_le_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ hk₂
    calc _ = c*((4/π^2)*k^2) := by ring
      _ ≤ c*Dk k^2 := mul_le_mul_of_nonneg_left h₅ hc.le
      _ ≤ _ := h₃
      _ = _ := by ring
  refine ((show e ≤ _ by rw [he]; exact min_le_right _ _).trans h₆).trans
    (measureReal_mono fun ω hω => ⟨?_,?_⟩)
  · refine le_trans ?_ hω.1.le
    exact mul_le_mul_of_nonneg_right (he₁.trans hR) (by positivity)
  · rw [mul_assoc]; exact hω.2

/-- The variance changes with the momentum by at most a multiple of the change of the momentum, with a
polynomial dependence on the time. -/
def Spectrum.HasModulus (X : Spectrum) : Prop :=
  ∃ (L : ℝ) (m : ℕ), 0 ≤ L ∧ ∀ k l t : ℝ, 0 ≤ t →
    |X.variance k t - X.variance l t| ≤ L*|k-l| *(1+t)^m

lemma Spectrum.signal_variance (X : Spectrum) (k t : ℝ) :
    Frequency.signal (X.I k) t = X.variance k t/2 := by
  rw [Frequency.signal,X.variance_kernel]

lemma Spectrum.HasModulus.signal (h : X.HasModulus) : ∃ (L : ℝ) (m : ℕ), 0 ≤ L ∧ ∀ k l t : ℝ,
    |Frequency.signal (X.I k) t - Frequency.signal (X.I l) t| ≤ L*|k-l| *(1+|t|)^m := by
  obtain ⟨L,m,hL,h⟩ := h
  refine ⟨L,m,hL,fun k l t => ?_⟩
  rw [← Frequency.signal_even (X.I k),← Frequency.signal_even (X.I l),X.signal_variance,
    X.signal_variance,← sub_div,abs_div,abs_two]
  exact (half_le_self (abs_nonneg _)).trans (h k l _ (abs_nonneg t))

/-- The current spectra have all even moments, and their variances grow at most like the power `4/3`
of the time, uniformly in the momentum. -/
lemma Spectrum.HasRate.growth (h : X.HasRate G) (hG : ∀ p, |G p| ≤ A) :
    ∃ (M : ℕ → ℝ) (C : ℝ), ∀ k : ℝ, |k| ≤ π → Frequency.CriticalGrowth (X.I k) M C := by
  obtain ⟨δ,B,_,hc⟩ := h.current hG one_pos
  obtain ⟨M₀,hM₀,hX⟩ := X.currentBound
  have hδ := hc.delta_pos
  have hδ' := hc.delta_le
  have hB := hc.const_pos
  have hA : 0 ≤ A := (abs_nonneg _).trans (hG 0)
  choose M hM using X.currentEven
  refine ⟨M,A+B+M₀,fun k hk => ⟨inferInstance,fun n => (hM n k).1,fun n => (hM n k).2,
    fun t ht => ?_⟩⟩
  have hp : 0 < t^(4/3:ℝ) := by positivity
  rcases le_total t 1 with h₁ | h₁
  · refine (Frequency.signal_mass (X.I k) t).trans ?_
    have h₂ : t^2 ≤ t^(4/3:ℝ) := by
      rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_ge ht h₁ (by norm_num)
    have h₃ : (X.I k).real univ/2 ≤ A+B+M₀ := by
      linarith [hX k,measureReal_nonneg (μ := X.I k) (s := univ)]
    exact mul_le_mul h₃ h₂ (sq_nonneg _) (by positivity)
  · have h₂ := hc.transform k 1 one_pos hk t
    rw [scaled_kernel one_pos,Real.one_rpow,one_mul,Real.one_rpow,Real.one_rpow,div_one,
      abs_of_pos ht,div_one,mul_one] at h₂
    have h₃ := (abs_le.mp h₂).2
    have h₄ : t^(4/3-δ) ≤ t^(4/3:ℝ) := Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)
    have h₅ : 2*t^(4/3:ℝ)*G (k*t^(2/3:ℝ)) ≤ 2*t^(4/3:ℝ)*A :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hG _)) (by positivity)
    have h₆ : B*t^(4/3-δ) ≤ B*t^(4/3:ℝ) := mul_le_mul_of_nonneg_left h₄ hB.le
    unfold Frequency.signal
    nlinarith

/-- The absolute frequency moments in terms of the current, by the Ward identity. -/
lemma Spectrum.ward_moment (X : Spectrum) {p : ℝ} (hp : 0 < p) (k : ℝ) :
    freqMoment (X.S k) p = Dk k^2*∫ ω, |ω|^(p-2) ∂X.I k := by
  have hf : Measurable fun ω : ℝ => ENNReal.ofReal (ω^2) := by fun_prop
  have h := integral_withDensity_eq_integral_toReal_smul (μ := X.S k) hf
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun ω : ℝ => |ω|^(p-2))
  rw [X.ward,integral_smul_measure,ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
  rcases eq_or_ne ω 0 with rfl | hω
  · simp [Real.zero_rpow hp.ne']
  · rw [← sq_abs ω,← Real.rpow_two,← Real.rpow_add (abs_pos.mpr hω)]
    congr 1; ring

/-- The absolute moments of an order below two as time integrals of the variance. -/
lemma Spectrum.signal_moment (X : Spectrum) {p k : ℝ} (hk : 0 < Dk k) (hp : 0 < p) (hp₂ : p < 2) :
    IntegrableOn (fun t => Frequency.signal (X.I k) t*weight p t) (Ioi 0) ∧
    momentNormalizer p*(freqMoment (X.S k) p/Dk k^2) =
      ∫ t in Ioi 0, Frequency.signal (X.I k) t*weight p t := by
  obtain ⟨hi,he⟩ := absolute_moment_formula (X.S k) hp hp₂
    (Transport.integrable_freqMoment_le_two hp.le hp₂.le (X.spin_sq_integrable k))
  have hD : Dk k^2 ≠ 0 := by positivity
  have hf (t : ℝ) : Frequency.signal (X.I k) t*weight p t = X.departure k t*weight p t/Dk k^2 := by
    rw [X.signal_variance,X.departure_variance]; field_simp
  simp only [hf]
  refine ⟨hi.div_const _,?_⟩
  rw [integral_div]
  refine Eq.trans ?_ (congrArg (·/Dk k^2) he.symm)
  ring

/-- **The absolute moments above the order `4/3`.** After division by the square of the momentum factor
they converge to a moment of the current spectrum at the momentum zero, with a power of the momentum
as the rate. -/
theorem Spectrum.HasRate.high_moment (h : X.HasRate G) (hG : ∀ p, |G p| ≤ A) (hg : 0 < G 0)
    (hol : ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ L > 0, ∀ p y : ℝ, |G p-G y| ≤ L*|p-y|^θ)
    (hmod : X.HasModulus) {p : ℝ} (hp : 4/3 < p) :
    Integrable (fun ω => |ω|^(p-2)) (X.I 0) ∧ 0 < (∫ ω, |ω|^(p-2) ∂X.I 0) ∧
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℝ, 0 < |k| → |k| ≤ π →
      |freqMoment (X.S k) p/Dk k^2 - ∫ ω, |ω|^(p-2) ∂X.I 0| ≤ C*|k|^η := by
  obtain ⟨M,C,hM⟩ := h.growth hG
  obtain ⟨L,m,hL,hl⟩ := hmod.signal
  obtain ⟨B,η,hB,hη,hc⟩ := Frequency.power_comparison M C m hp
  have h₀ := hM 0 (by rw [abs_zero]; exact pi_pos.le)
  obtain ⟨n,hn⟩ := exists_nat_gt p
  have hi := (h₀.difference_formula hp (by linarith : p < 2*((n:ℝ)+1))).2.1
  refine ⟨hi,?_,B*(L+1)^η,η,by positivity,hη,fun k hk hk' => ?_⟩
  · refine (integral_pos_iff_support_of_nonneg (fun ω => by positivity) hi).mpr ?_
    have h₁ : 0 < (X.I 0) univ := by
      obtain ⟨_,D,η',hD,hη',_,hint⟩ := h.interval hG hg hol
      by_contra h₂
      have h₃ : X.I 0 = 0 := Measure.measure_univ_eq_zero.mp (le_antisymm (not_lt.mp h₂) zero_le)
      have h₄ : Tendsto (fun v : ℝ => D*v^η') (𝓝[>] 0) (𝓝 0) := by
        have h₅ : Continuous fun v : ℝ => D*v^η' :=
          continuous_const.mul (Real.continuous_rpow_const hη'.le)
        have h₆ := (h₅.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        rwa [Real.zero_rpow hη'.ne',mul_zero] at h₆
      have h₅ := coefficient_pos hg
      have h₆ : 3*Optical.coefficient G ≤ 0 := by
        refine ge_of_tendsto h₄ ?_
        filter_upwards [self_mem_nhdsWithin] with v hv
        have h₇ := hint 0 v hv (by rw [abs_zero]; exact pi_pos.le)
        rw [Spectrum.currentMass,h₃,measureReal_zero_apply,mul_zero,zero_sub,abs_neg,abs_zero,
          zero_div,Real.zero_rpow hη'.ne',add_zero] at h₇
        exact (le_abs_self _).trans h₇
      linarith
    refine h₁.trans_le (le_of_eq (measure_congr ?_))
    filter_upwards [h₀.zero] with ω hω
    exact ⟨fun _ => (by positivity : 0 < |ω|^(p-2)).ne',fun _ => mem_univ _⟩
  · have hD : 0 < Dk k := lt_of_lt_of_le (by positivity) (Dk_ge_abs_jordan hk')
    rw [X.ward_moment (by linarith),mul_div_cancel_left₀ _ (by positivity)]
    refine (hc (hM k hk') h₀ (by positivity : 0 < (L+1)*|k|) fun t => ?_).trans_eq ?_
    · refine (hl k 0 t).trans ?_
      rw [sub_zero]
      gcongr
      linarith
    · rw [Real.mul_rpow (by positivity) hk.le,mul_assoc]

/-- **The absolute moment of the order `4/3`.** After division by the square of the momentum factor it is
a logarithm of the momentum, with a coefficient that is determined by `G 0`, plus a constant and an
error that is a power of the momentum. The constant also depends on the current spectrum at the
momentum zero. -/
theorem Spectrum.HasRate.critical_moment (h : X.HasRate G) (hG : ∀ p, |G p| ≤ A)
    (hGc : Continuous G) (he : Function.Even G) (hi : Integrable G)
    (hol : ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ L > 0, ∀ p y : ℝ, |G p-G y| ≤ L*|p-y|^θ)
    (hmod : X.HasModulus) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℝ, 0 < |k| → |k| ≤ 1 →
      |freqMoment (X.S k) (4/3)/Dk k^2 - 3*Optical.coefficient G*log (1/|k|) -
        Frequency.endpointConstant X.I G| ≤ C*|k|^η := by
  obtain ⟨δ,B,_,hc⟩ := h.current hG one_pos
  obtain ⟨M,_,hX⟩ := X.currentBound
  obtain ⟨L,m,hL,hl⟩ := hmod.signal
  obtain ⟨H,hH,hh⟩ := hol (1/2) (by norm_num) (by norm_num)
  have hf : Frequency.CriticalFamily X.I G δ B M L m :=
    ⟨fun _ => inferInstance,hc,hX,hL,fun k t _ => by simpa only [sub_zero] using hl k 0 t⟩
  obtain ⟨_,_,C,η,hC,hη,hr⟩ := hf.expansion hGc he hi hH.le hh
  refine ⟨C,η,hC,hη,fun k hk hk' => ?_⟩
  have hD : 0 < Dk k := lt_of_lt_of_le (by positivity)
    (Dk_ge_abs_jordan (hk'.trans (by linarith [pi_gt_three])))
  obtain ⟨h₁,h₂⟩ := X.signal_moment hD (by norm_num : (0:ℝ) < 4/3) (by norm_num)
  exact hr k _ hk hk' h₁ h₂

end Kpz.ThermalTransport
