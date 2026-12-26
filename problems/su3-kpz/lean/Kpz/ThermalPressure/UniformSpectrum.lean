import Kpz.ThermalCells.SiteTail
import Kpz.ThermalCells.SpinBalance
import Kpz.ThermalPressure.UniformAsymmetry
import Kpz.ThermalTransport.BalancedLimits
import Kpz.ThermalTransport.LocalCurrent

/-!
# Thermal spectra of the flows

For a flow with a nonzero time factor, the current spectrum has the exponent two thirds at small
frequencies, uniformly in the momentum and without a logarithm. On the scale `v` of the frequency and
`v^(2/3)` of the momentum it converges to the measures of the trace state, after a change of units by
powers of `flowScale`. The same is true of the limiting law of the frequencies, of the tail of the
charge spectrum, and of the absolute frequency moments up to the order `4/3`. The moments of higher
orders are determined by the current spectrum at the momentum zero.

The spectra in this file are the original ones. They need not be symmetric in the frequency, because a
flow need not be invariant under reflections. The profile is first proved for symmetrized spectra, and
detailed balance shows that the difference is of lower order (`spectrum_rate`, `spectrum_sine`).
-/

noncomputable section

open MeasureTheory Real Filter Set
open scoped Topology BoundedContinuousFunction

namespace Kpz.ThermalPressure.Kernel
open Kpz.LaxFamily Kpz.Profile Kpz.Profile.Scatter Kpz.ThermalTransport Kpz.ThermalHierarchy
open Kpz.Yangian Pulse Matrix Kpz.Transport Kpz.Fibre

variable {n d p m : ℕ} [NeZero d] [NeZero p] [NeZero m] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
  {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ} {c : Flows} {β : ℝ} {v : Fin n → ℝ}

/-- The profile of the trace state is Hölder continuous of every order below one. -/
lemma profile_holder [NeZero (d-1)] (hd₂ : 2 ≤ d) (hΓ : StrongLimit q Γ) (hq : qᴴ = q)
    (hq₀ : q ≠ 0) (hqt : trace q = 0) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ L > 0, ∀ x y : ℝ, |Γ x - Γ y| ≤ L*|x-y|^θ := by
  obtain ⟨_,G,_,h,_,_,_,hm,_⟩ := exchange_profile hd₂ hq hq₀ hqt
  rw [hΓ.unique h]
  exact h.holder hd₂ hq hq₀ hqt hm hθ hθ'

/-- The Hölder bound on the dilated line. -/
lemma dilated_holder [NeZero (d-1)] (hd₂ : 2 ≤ d) (hΓ : StrongLimit q Γ) (hq : qᴴ = q)
    (hq₀ : q ≠ 0) (hqt : trace q = 0) {κ : ℝ} (hκ : 0 < κ) (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ L > 0, ∀ x y : ℝ, |κ^2*Γ (κ*x) - κ^2*Γ (κ*y)| ≤ L*|x-y|^θ := by
  obtain ⟨L,hL,h⟩ := profile_holder hd₂ hΓ hq hq₀ hqt hθ hθ'
  refine ⟨κ^2*L*κ^θ,by positivity,fun x y => ?_⟩
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < κ^2)]
  refine (mul_le_mul_of_nonneg_left (h _ _) (by positivity)).trans (le_of_eq ?_)
  rw [← mul_sub,abs_mul,abs_of_pos hκ,Real.mul_rpow hκ.le (abs_nonneg _)]
  ring

lemma dilated_coefficient (Γ : ℝ → ℝ) (κ : ℝ) :
    Optical.coefficient (fun x => κ^2*Γ (κ*x)) = κ^2*Optical.coefficient Γ := by
  unfold Optical.coefficient
  simp only [mul_zero]
  rw [mul_div_assoc]

/-- The limiting law of the frequencies on the dilated line. -/
lemma dilated_law {P : ProbabilityMeasure ℝ} (hP : FrequencyLaw Γ P) {κ : ℝ} (hκ : 0 < κ) :
    FrequencyLaw (fun x => κ^2*Γ (κ*x))
      (P.map (κ^(3/2:ℝ)*·)) := by
  intro t
  have h₁ : (|κ^(3/2:ℝ)*t|)^(2/3:ℝ) = κ*|t|^(2/3:ℝ) := by
    rw [abs_mul,abs_of_pos (by positivity),Real.mul_rpow (by positivity) (abs_nonneg _),
      ← Real.rpow_mul hκ.le]
    norm_num
  rw [ProbabilityMeasure.toMeasure_map,charFun_map_mul,hP]
  unfold frequencyResponse Kpz.Profile.response
  rw [h₁]
  push_cast
  ring

/-- At infinite temperature the scale of a flow on fundamental sites is the power `2/3` of the
coefficient of exchange. -/
lemma flowScale_trace (hd : 0 < d-1)
    (D : RectangleModule (Fin p) d ((((⟨0,hd⟩,0)) : RowIndex d).1.val+1)
      ((((⟨0,hd⟩,0)) : RowIndex d).2+1)) (c : Flows) :
    flowScale hS D c 0 = |c 0|^(2/3:ℝ) := by
  have h₁ : spaceRate hS D ((0:ℝ) • c) = 1 := by
    rw [zero_smul,← siteRatio_fundamental hd,← spaceFactor_zero hS D,spaceFactor,
      Finsupp.single_zero]
  rw [flowScale,h₁,flowTime_zero,siteRatio_fundamental,one_mul,div_one]

section
variable [NeZero (d-1)] (hd₂ : 2 ≤ d) (hΓ : StrongLimit q Γ) (hq : qᴴ = q) (hq₀ : q ≠ 0)
  (hqt : trace q = 0) (hc : Periodic.width c + 1 ≤ m) (hJ : flowTime hS D c β ≠ 0) (hv : v ≠ 0)
include hd₂ hΓ hq hq₀ hqt hJ

omit [NeZero (d-1)] in
/-- The regularity of the profile on the dilated line that is used below. -/
lemma dilated_data : (0 < flowScale hS D c β^2*Γ (flowScale hS D c β*0)) ∧
    Function.Even (fun x => flowScale hS D c β^2*Γ (flowScale hS D c β*x)) ∧
    (∀ x, x^2*|flowScale hS D c β^2*Γ (flowScale hS D c β*x)| ≤ 2) := by
  have hκ := flowScale_pos hS D hJ
  refine ⟨?_,fun x => ?_,fun x => ?_⟩
  · rw [mul_zero]
    have := hΓ.zero_pos hd₂ hq hq₀ hqt
    positivity
  · simp only [mul_neg]
    rw [hΓ.even hd₂ hq hq₀ hqt]
  · rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hΓ.nonneg _)),dilated_square,dilated]
    linarith [(abs_le.mp (hΓ.response_bounds hd₂ hq hq₀ hqt (flowScale hS D c β*x))).1]

omit [NeZero (d-1)] hJ in
lemma dilated_integrable (h : flowScale hS D c β ≠ 0) :
    Integrable fun x => flowScale hS D c β^2*Γ (flowScale hS D c β*x) :=
  ((hΓ.integrable hd₂ hq hq₀ hqt).comp_mul_left' h).const_mul _

/-- The variance of the integrated site current has the profile with a rate. -/
theorem spectrum_rate : (siteCharges hS D hc β hv).spectrum.HasRate
    fun x => flowScale hS D c β^2*Γ (flowScale hS D c β*x) :=
  Charge.rate_of_symm ((Kpz.ThermalDefect.Slots.Rectangular.chain hS D).physical_balanced hc v β (site_act hS D hv))
    (uniform_profile hS D hd₂ hΓ hq hq₀ hqt hc hJ hv)

/-- The odd part of the spectrum grows more slowly than the variance. -/
theorem spectrum_sine : (siteCharges hS D hc β hv).spectrum.HasSine :=
  Charge.sine_of_symm ((Kpz.ThermalDefect.Slots.Rectangular.chain hS D).physical_balanced hc v β (site_act hS D hv))
    (uniform_asymmetry hS D hd₂ hΓ hq hq₀ hqt hc hJ hv)
    (uniform_sine hS D hd₂ hΓ hq hq₀ hqt hc hJ hv)

omit [NeZero (d-1)] hd₂ hΓ hq hq₀ hqt hJ in
/-- The variance is a Lipschitz function of the momentum, with a constant that is polynomial in the
time. -/
theorem spectrum_modulus : (siteCharges hS D hc β hv).spectrum.HasModulus :=
  Charge.modulus_of_tempered ((Kpz.ThermalDefect.Slots.Rectangular.chain hS D).physical_tempered hc v β (site_act hS D hv))

/-- **The current spectrum at a finite temperature.** The mass of the frequencies `|ω| ≤ v` is at
most of the order `v^(2/3)` at every momentum. If `|k|` is small compared with `v^(2/3)`, then its
coefficient is the one of the trace state times the square of `flowScale`. -/
theorem uniform_current :
    (∃ C : ℝ, 0 < C ∧ ∀ k w : ℝ, 0 < w → |k| ≤ π →
      (siteCharges hS D hc β hv).spectrum.currentMass k w ≤ C*w^(2/3:ℝ)) ∧
    ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ k w : ℝ, 0 < w → |k| ≤ π →
      |w^(-2/3:ℝ)*(siteCharges hS D hc β hv).spectrum.currentMass k w -
        3*(flowScale hS D c β^2*Optical.coefficient Γ)| ≤ K*(w^η + (|k|/w^(2/3:ℝ))^η) := by
  obtain ⟨_,C,hC,_⟩ := dilated_bounds hd₂ hΓ hq hq₀ hqt (flowScale hS D c β)
  obtain ⟨h₀,_,_⟩ := dilated_data hS D hd₂ hΓ hq hq₀ hqt hJ
  obtain ⟨h₁,K,η,hK,hη,_,h₂⟩ := Spectrum.HasRate.interval
    (spectrum_rate hS D hd₂ hΓ hq hq₀ hqt hc hJ hv) hC h₀
    (dilated_holder hd₂ hΓ hq hq₀ hqt (flowScale_pos hS D hJ))
  rw [dilated_coefficient] at h₂
  exact ⟨h₁,K,η,hK,hη,h₂⟩

/-- At the momentum zero the current spectrum is asymptotic to a multiple of `w^(2/3)`. -/
theorem uniform_optical :
    0 < 3*(flowScale hS D c β^2*Optical.coefficient Γ) ∧
    ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ w : ℝ, 0 < w →
      |w^(-2/3:ℝ)*(siteCharges hS D hc β hv).spectrum.currentMass 0 w -
        3*(flowScale hS D c β^2*Optical.coefficient Γ)| ≤ K*w^η := by
  obtain ⟨_,K,η,hK,hη,h⟩ := uniform_current hS D hd₂ hΓ hq hq₀ hqt hc hJ hv
  have h₀ := Optical.coefficient_pos (hΓ.zero_pos hd₂ hq hq₀ hqt)
  have h₁ := flowScale_pos hS D hJ
  refine ⟨by positivity,K,η,hK,hη,fun w hw => ?_⟩
  have h₂ := h 0 w hw (by rw [abs_zero]; exact pi_pos.le)
  rwa [abs_zero,zero_div,Real.zero_rpow hη.ne',add_zero] at h₂

/-- **The tail of the charge spectrum at a finite temperature.** -/
theorem uniform_tail :
    ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ k w : ℝ, 0 < w → |k| ≤ π →
      |w^(4/3:ℝ)*Frequency.tail ((siteCharges hS D hc β hv).spectrum.S k) w -
        Dk k^2*(3*(flowScale hS D c β^2*Optical.coefficient Γ))/2| ≤
          K*Dk k^2*(w^η + (|k|/w^(2/3:ℝ))^η) := by
  obtain ⟨_,C,hC,_⟩ := dilated_bounds hd₂ hΓ hq hq₀ hqt (flowScale hS D c β)
  obtain ⟨h₀,_,_⟩ := dilated_data hS D hd₂ hΓ hq hq₀ hqt hJ
  have h := Spectrum.HasRate.tail
    (spectrum_rate hS D hd₂ hΓ hq hq₀ hqt hc hJ hv) hC h₀
    (dilated_holder hd₂ hΓ hq hq₀ hqt (flowScale_pos hS D hJ))
  rwa [dilated_coefficient] at h

/-- **Two-sided bounds on a frequency band at a finite temperature.** For frequencies above a multiple
of `|k|^(3/2)` and below a constant, the mass of the band `v < |ω| ≤ a v` is between two positive
multiples of the square of the momentum factor times `v^(-4/3)`. -/
theorem uniform_band {a : ℝ} (ha : 1 < a) :
    ∃ c₀ C R r : ℝ, 0 < c₀ ∧ 0 < C ∧ 1 ≤ R ∧ 0 < r ∧ r ≤ 1 ∧ ∀ k w : ℝ, 0 < w → |k| ≤ π →
      R*|k|^(3/2:ℝ) ≤ w → w ≤ r →
        c₀*Dk k^2 ≤ w^(4/3:ℝ)*
          ((siteCharges hS D hc β hv).spectrum.S k).real {ω | w < |ω| ∧ |ω| ≤ a*w} ∧
        w^(4/3:ℝ)*((siteCharges hS D hc β hv).spectrum.S k).real {ω | w < |ω| ∧ |ω| ≤ a*w} ≤
          C*Dk k^2 := by
  obtain ⟨_,C,hC,_⟩ := dilated_bounds hd₂ hΓ hq hq₀ hqt (flowScale hS D c β)
  obtain ⟨h₀,_,_⟩ := dilated_data hS D hd₂ hΓ hq hq₀ hqt hJ
  exact Spectrum.HasRate.band_bounds (spectrum_rate hS D hd₂ hΓ hq hq₀ hqt hc hJ hv) hC h₀
    (dilated_holder hd₂ hΓ hq hq₀ hqt (flowScale_pos hS D hJ)) ha

/-- A positive part of the charge spectrum at a small momentum is on the scale `|k|^(3/2)`. -/
theorem uniform_scale :
    ∃ c₀ C k₀ : ℝ, 0 < c₀ ∧ c₀ < C ∧ 0 < k₀ ∧ ∀ k : ℝ, 0 < |k| → |k| ≤ k₀ →
      c₀ ≤ ((siteCharges hS D hc β hv).spectrum.S k).real
        {ω | c₀*|k|^(3/2:ℝ) ≤ |ω| ∧ |ω| ≤ C*|k|^(3/2:ℝ)} := by
  obtain ⟨_,C,hC,_⟩ := dilated_bounds hd₂ hΓ hq hq₀ hqt (flowScale hS D c β)
  obtain ⟨h₀,_,_⟩ := dilated_data hS D hd₂ hΓ hq hq₀ hqt hJ
  exact Spectrum.HasRate.frequency_scale (spectrum_rate hS D hd₂ hΓ hq hq₀ hqt hc hJ hv) hC h₀
    (dilated_holder hd₂ hΓ hq hq₀ hqt (flowScale_pos hS D hJ))

/-- **The law of the frequencies at a finite temperature.** The frequency divided by `|k|^(3/2)`
converges in law, and the total mass of the charge spectrum tends to one. The limit is the symmetric
law of the trace state times the power `3/2` of `flowScale`. The absolute moments below the order
`4/3` converge with a power of `|k|` as the rate. -/
theorem uniform_frequency : ∃ P : ProbabilityMeasure ℝ, FrequencyLaw Γ P ∧
    (P : Measure ℝ).map (fun y => -y) = P ∧
    Tendsto (fun k => ((siteCharges hS D hc β hv).spectrum.S k).real univ) (𝓝[≠] 0) (𝓝 1) ∧
    (∀ f : ℝ →ᵇ ℝ, Tendsto (fun k => ∫ ω, f (ω/|k|^(3/2:ℝ))
      ∂(siteCharges hS D hc β hv).spectrum.S k) (𝓝[≠] 0)
        (𝓝 (∫ y, f (flowScale hS D c β^(3/2:ℝ)*y) ∂(P : Measure ℝ)))) ∧
    ∀ r : ℝ, 0 < r → r < 4/3 → ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ k : ℝ, 0 < |k| → |k| ≤ 1 →
      |freqMoment ((siteCharges hS D hc β hv).spectrum.S k) r/|k|^(3*r/2) -
        flowScale hS D c β^(3*r/2)*freqMoment (P : Measure ℝ) r| ≤ K*|k|^η := by
  obtain ⟨_,C,hC,_⟩ := dilated_bounds hd₂ hΓ hq hq₀ hqt (flowScale hS D c β)
  obtain ⟨_,h₁,h₂⟩ := dilated_data hS D hd₂ hΓ hq hq₀ hqt hJ
  have hκ := flowScale_pos hS D hJ
  obtain ⟨P,hP,_⟩ := hΓ.frequency_law hd₂ hq hq₀ hqt
  have hu := spectrum_rate hS D hd₂ hΓ hq hq₀ hqt hc hJ hv
  have hP' := dilated_law hP hκ
  have hm := (siteCharges hS D hc β hv).mass_limit
  refine ⟨P,hP,hP.symmetric,hm,fun f => ?_,fun r hr hr' => ?_⟩
  · have h := Spectrum.HasRate.frequency_limit hu (spectrum_sine hS D hd₂ hΓ hq hq₀ hqt hc hJ hv) hm hC
      h₁ h₂ hP' f
    have h₃ : ∫ y, f y ∂(P.map (flowScale hS D c β^(3/2:ℝ)*·) : Measure ℝ) =
        ∫ y, f (flowScale hS D c β^(3/2:ℝ)*y) ∂(P : Measure ℝ) := by
      rw [ProbabilityMeasure.toMeasure_map]
      exact integral_map (by fun_prop) f.continuous.measurable.aestronglyMeasurable
    rwa [h₃] at h
  · have h := Spectrum.HasRate.frequency_moment hu hC h₁ h₂ hP' hr hr'
    have h₃ : freqMoment (P.map (flowScale hS D c β^(3/2:ℝ)*·) : Measure ℝ) r =
        flowScale hS D c β^(3*r/2)*freqMoment (P : Measure ℝ) r := by
      unfold freqMoment
      rw [ProbabilityMeasure.toMeasure_map,integral_map (by fun_prop)
        (by fun_prop : Measurable fun x : ℝ => |x|^r).aestronglyMeasurable,← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only
      rw [abs_mul,abs_of_pos (by positivity),Real.mul_rpow (by positivity) (abs_nonneg _),
        ← Real.rpow_mul hκ.le]
      congr 2; ring
    rwa [h₃] at h

/-- **The joint limit of the current spectrum at a finite temperature.** Let the frequency scale `w`
tend to zero, with a momentum such that `k/w^(2/3)` converges to `κ`. Then the rescaled current
spectrum converges to a measure `joint`. For `κ ≠ 0` this measure has the density `y²/κ²` with respect
to the law of the frequencies at the momentum `κ`, and for `κ = 0` it is a multiple of
`|y|^(-1/3) dy`. For smooth tests the error is a power of `w`, uniformly in the momentum. -/
theorem uniform_joint : ∃ P : ProbabilityMeasure ℝ, FrequencyLaw Γ P ∧
    (∀ {ι : Type*} {l : Filter ι} {w k : ι → ℝ} {κ : ℝ}, Tendsto w l (𝓝[>] 0) →
      Tendsto (fun i => k i/(w i)^(2/3:ℝ)) l (𝓝 κ) → ∀ {f : ℝ → ℝ}, Continuous f →
        HasCompactSupport f →
          Tendsto (fun i => (w i)^(-2/3:ℝ)*
            (∫ ω, f (ω/w i) ∂(siteCharges hS D hc β hv).spectrum.I (k i))) l
              (𝓝 (∫ y, f y ∂Optical.joint (fun x => flowScale hS D c β^2*Γ (flowScale hS D c β*x))
                (P.map (flowScale hS D c β^(3/2:ℝ)*·)) κ))) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ {f : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∃ C : ℝ, 0 < C ∧ ∀ k w : ℝ, 0 < w → w ≤ 1 → |k| ≤ π →
        |w^(-2/3:ℝ)*(∫ ω, f (ω/w) ∂(siteCharges hS D hc β hv).spectrum.I k) -
          ∫ y, f y ∂Optical.joint (fun x => flowScale hS D c β^2*Γ (flowScale hS D c β*x))
            (P.map (flowScale hS D c β^(3/2:ℝ)*·)) (k/w^(2/3:ℝ))| ≤ C*w^η := by
  obtain ⟨hcont,C,hC,_⟩ := dilated_bounds hd₂ hΓ hq hq₀ hqt (flowScale hS D c β)
  obtain ⟨h₀,h₁,_⟩ := dilated_data hS D hd₂ hΓ hq hq₀ hqt hJ
  have hκ := flowScale_pos hS D hJ
  obtain ⟨P,hP,_⟩ := hΓ.frequency_law hd₂ hq hq₀ hqt
  have hu := spectrum_rate hS D hd₂ hΓ hq hq₀ hqt hc hJ hv
  have hs := spectrum_sine hS D hd₂ hΓ hq hq₀ hqt hc hJ hv
  have hP' := dilated_law hP hκ
  exact ⟨P,hP,fun hw hk _ hf hfc => Spectrum.HasRate.joint_limit hu hs hC
    (fun x => mul_nonneg (sq_nonneg _) (hΓ.nonneg _)) hcont h₁ h₀ hP' hw hk hf hfc,
    Spectrum.HasRate.joint_rate hu hs hC h₁ h₀ hP'⟩

omit [NeZero (d-1)] hd₂ hΓ hq hq₀ hqt in
/-- The coefficient of the first absolute spatial moment on the dilated line. -/
lemma dilated_first : momentCoefficient (fun x => flowScale hS D c β^2*Γ (flowScale hS D c β*x)) 1 =
    flowScale hS D c β*momentCoefficient Γ 1 := by
  have h := dilated_moment (Γ := Γ) (flowScale_pos hS D hJ) (ℓ := 1)
  rw [Real.rpow_one] at h
  rw [← h]
  unfold momentCoefficient
  simp only [Kpz.Profile.response,sub_sub_cancel,dilated_square]

/-- **The spectrum of the current through one bond at a finite temperature.** The average of the
current spectra over the momenta has the density `|y|^(1/3)` on small scales of the frequency. Its
coefficient is the one of the trace state times `flowScale`. -/
theorem uniform_local :
    Optical.localCoefficient (fun x => flowScale hS D c β^2*Γ (flowScale hS D c β*x)) =
      flowScale hS D c β*Optical.localCoefficient Γ ∧
    (∀ {f : ℝ → ℝ}, Continuous f → HasCompactSupport f →
      Tendsto (fun w : ℝ => w^(-4/3:ℝ)*
        (∫ ω, f (ω/w) ∂(siteCharges hS D hc β hv).spectrum.averaged)) (𝓝[>] 0)
          (𝓝 (∫ y, f y ∂Optical.localLimit
            (fun x => flowScale hS D c β^2*Γ (flowScale hS D c β*x))))) ∧
    ∃ η : ℝ, 0 < η ∧ ∀ {f : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∃ C : ℝ, 0 < C ∧ ∀ w : ℝ, 0 < w → w ≤ 1 →
        |w^(-4/3:ℝ)*(∫ ω, f (ω/w) ∂(siteCharges hS D hc β hv).spectrum.averaged) -
          ∫ y, f y ∂Optical.localLimit (fun x => flowScale hS D c β^2*Γ (flowScale hS D c β*x))| ≤
            C*w^η := by
  obtain ⟨_,C,hC,_⟩ := dilated_bounds hd₂ hΓ hq hq₀ hqt (flowScale hS D c β)
  obtain ⟨_,h₁,h₂⟩ := dilated_data hS D hd₂ hΓ hq hq₀ hqt hJ
  have hκ := flowScale_pos hS D hJ
  have hu := spectrum_rate hS D hd₂ hΓ hq hq₀ hqt hc hJ hv
  have hs := spectrum_sine hS D hd₂ hΓ hq hq₀ hqt hc hJ hv
  have hi := dilated_integrable hS D (c := c) (β := β) hd₂ hΓ hq hq₀ hqt hκ.ne'
  have hm : 0 < momentCoefficient (fun x => flowScale hS D c β^2*Γ (flowScale hS D c β*x)) 1 := by
    rw [dilated_first hS D hJ]
    exact mul_pos hκ (hΓ.momentCoefficient_pos hd₂ hq hq₀ hqt (by norm_num) (by norm_num))
  have hW := (siteCharges hS D hc β hv).weak
  have hW' := (siteCharges hS D hc β hv).weak_spin
  refine ⟨?_,fun hf hfc => Spectrum.HasRate.local_limit hu hs hW hW' hC hi h₁ h₂ hm hf hfc,
    Spectrum.HasRate.local_rate hu hs hW hW' hC hi h₁ h₂ hm⟩
  unfold Optical.localCoefficient
  rw [dilated_first hS D hJ,mul_div_assoc]

/-- **The absolute frequency moment of the order `4/3` at a finite temperature.** After division by the
square of the momentum factor it is a logarithm of the momentum plus a constant. The coefficient of
the logarithm is the one of the trace state times the square of `flowScale`, and the constant depends
on the state. -/
theorem uniform_critical : ∃ B K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ k : ℝ, 0 < |k| → |k| ≤ 1 →
    |freqMoment ((siteCharges hS D hc β hv).spectrum.S k) (4/3)/Dk k^2 -
      3*(flowScale hS D c β^2*Optical.coefficient Γ)*log (1/|k|) - B| ≤ K*|k|^η := by
  obtain ⟨hcont,C,hC,_⟩ := dilated_bounds hd₂ hΓ hq hq₀ hqt (flowScale hS D c β)
  obtain ⟨_,h₁,_⟩ := dilated_data hS D hd₂ hΓ hq hq₀ hqt hJ
  have hκ := flowScale_pos hS D hJ
  obtain ⟨K,η,hK,hη,h⟩ := Spectrum.HasRate.critical_moment
    (spectrum_rate hS D hd₂ hΓ hq hq₀ hqt hc hJ hv) hC hcont h₁
    (dilated_integrable hS D (c := c) (β := β) hd₂ hΓ hq hq₀ hqt hκ.ne')
    (dilated_holder hd₂ hΓ hq hq₀ hqt hκ) (spectrum_modulus hS D hc hv)
  rw [dilated_coefficient] at h
  exact ⟨_,K,η,hK,hη,h⟩

/-- **The absolute frequency moments above the order `4/3` at a finite temperature.** After division
by the square of the momentum factor they converge to a moment of the current spectrum at the momentum
zero, which is positive and finite. -/
theorem uniform_high {r : ℝ} (hr : 4/3 < r) :
    Integrable (fun ω => |ω|^(r-2)) ((siteCharges hS D hc β hv).spectrum.I 0) ∧
    0 < (∫ ω, |ω|^(r-2) ∂(siteCharges hS D hc β hv).spectrum.I 0) ∧
    ∃ K η : ℝ, 0 < K ∧ 0 < η ∧ ∀ k : ℝ, 0 < |k| → |k| ≤ π →
      |freqMoment ((siteCharges hS D hc β hv).spectrum.S k) r/Dk k^2 -
        ∫ ω, |ω|^(r-2) ∂(siteCharges hS D hc β hv).spectrum.I 0| ≤ K*|k|^η := by
  obtain ⟨_,C,hC,_⟩ := dilated_bounds hd₂ hΓ hq hq₀ hqt (flowScale hS D c β)
  obtain ⟨h₀,_,_⟩ := dilated_data hS D hd₂ hΓ hq hq₀ hqt hJ
  exact Spectrum.HasRate.high_moment (spectrum_rate hS D hd₂ hΓ hq hq₀ hqt hc hJ hv) hC h₀
    (dilated_holder hd₂ hΓ hq hq₀ hqt (flowScale_pos hS D hJ)) (spectrum_modulus hS D hc hv) hr

end

end Kpz.ThermalPressure.Kernel
