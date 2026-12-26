import Kpz.ThermalTransport.CurrentLimits
import Kpz.Profile.ScatterOpticalLocalMeasure
import Kpz.Profile.WaveStepMass
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# The momentum average of the current spectrum

The average of the current spectra over the Brillouin zone is the spectral measure of the current
through one bond. Its variance grows like the power `2/3` of the time, with a coefficient that is
determined by the integral of the profile (`averaged_variance`). The asymmetry of the average contains
a term that is linear in the time, which does not affect smooth tests, and a remainder that grows more
slowly than the variance (`averaged_odd`). On the scale `v` of the frequency the averaged measure
therefore converges to the density `localLimit G`, which vanishes like the cube root of the frequency
(`local_rate`, `local_limit`).
-/

noncomputable section

open MeasureTheory Real Filter Set ProbabilityTheory
open scoped Topology ENNReal BoundedContinuousFunction

namespace Kpz.ThermalTransport
open Kpz.Fibre Kpz.Transport Kpz.Profile Kpz.Profile.Optical Kpz.ZeroMomentum

/-- A weakly continuous family of finite measures is measurable. -/
lemma weak_measurable {I : ℝ → Measure ℝ} [∀ k, IsFiniteMeasure (I k)]
    (h : ThermalCurrent.Weak I) : Measurable I := by
  have hF (s : Set ℝ) (hs : IsClosed s) : Measurable fun k => I k s := by
    have h₁ (n : ℕ) : Measurable fun k => ∫⁻ x, (hs.apprSeq n x : ℝ≥0∞) ∂I k := by
      have h₂ (k : ℝ) : ∫⁻ x, (hs.apprSeq n x : ℝ≥0∞) ∂I k =
          ENNReal.ofReal (∫ x, (hs.apprSeq n x : ℝ) ∂I k) := by
        rw [← BoundedContinuousFunction.toReal_lintegral_coe_eq_integral,ENNReal.ofReal_toReal]
        exact (BoundedContinuousFunction.lintegral_lt_top_of_nnreal (I k) (hs.apprSeq n)).ne
      simp only [h₂]
      refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
      exact h (BoundedContinuousFunction.ofNormedAddCommGroup (fun x => (hs.apprSeq n x : ℝ))
        (NNReal.continuous_coe.comp (hs.apprSeq n).continuous) 1 fun x => by
          rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
          exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hs n x)
    exact measurable_of_tendsto_metrizable h₁ (tendsto_pi_nhds.mpr fun k =>
      HasOuterApproxClosed.tendsto_lintegral_apprSeq hs (I k))
  exact Measurable.measure_of_isPiSystem (S := {s | IsClosed s})
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
    (fun s hs => hF s hs) (hF univ isClosed_univ)

/-- The average of the current spectra over the momenta. -/
def Spectrum.averaged (X : Spectrum) : Measure ℝ := brillouin.bind X.I

variable {X : Spectrum} {G : ℝ → ℝ} {A : ℝ}

lemma Spectrum.averaged_finite (h : ThermalCurrent.Weak X.I) : IsFiniteMeasure X.averaged := by
  obtain ⟨M,_,hM⟩ := X.currentBound
  refine ⟨?_⟩
  rw [Spectrum.averaged,Measure.bind_apply MeasurableSet.univ (weak_measurable h).aemeasurable]
  refine (lintegral_mono fun k => ?_).trans_lt (?_ : ∫⁻ _, ENNReal.ofReal M ∂brillouin < ⊤)
  · rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (hM k)
  · rw [lintegral_const,measure_univ,mul_one]; exact ENNReal.ofReal_lt_top

/-- The integral of a bounded continuous function against the averaged measure. -/
lemma Spectrum.averaged_integral (h : ThermalCurrent.Weak X.I) {f : ℝ → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable (fun k => ∫ x, f x ∂X.I k) brillouin ∧
      ∫ x, f x ∂X.averaged = ∫ k, ∫ x, f x ∂X.I k ∂brillouin := by
  obtain ⟨M,_,hM⟩ := X.currentBound
  obtain ⟨κ,hκ⟩ : ∃ κ : Kernel ℝ ℝ, κ = ⟨X.I,weak_measurable h⟩ := ⟨_,rfl⟩
  have hκ' (k : ℝ) : κ k = X.I k := by rw [hκ]; rfl
  have : IsFiniteKernel κ := ⟨⟨ENNReal.ofReal M,ENNReal.ofReal_lt_top,fun k => by
    rw [hκ',← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (hM k)⟩⟩
  have hi : Integrable (fun x : ℝ × ℝ => f x.2) (brillouin ⊗ₘ κ) :=
    (integrable_const C).mono' (hf.measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ fun x => hC x.2)
  have h₁ : X.averaged = (brillouin ⊗ₘ κ).map Prod.snd := by
    have h₂ := Measure.snd_compProd brillouin κ
    rw [Measure.snd] at h₂
    rw [h₂,Spectrum.averaged]
    congr 1
    funext k; exact (hκ' k).symm
  constructor
  · have hc : Continuous fun k => ∫ x, f x ∂X.I k :=
      h (BoundedContinuousFunction.ofNormedAddCommGroup f hf C fun x =>
        (Real.norm_eq_abs _).trans_le (hC x))
    refine (integrable_const (|C| *M)).mono' hc.aestronglyMeasurable (ae_of_all _ fun k => ?_)
    refine (norm_integral_le_of_norm_le_const (C := |C|) (ae_of_all _ fun x =>
      (Real.norm_eq_abs _).trans_le ((hC x).trans (le_abs_self C)))).trans ?_
    exact mul_le_mul_of_nonneg_left (hM k) (abs_nonneg _)
  · rw [h₁,integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable,
      Measure.integral_compProd hi]
    simp only [hκ']

/-- The momentum average of a function that is bounded by `a` and by `c/k²`. -/
lemma average_bound {a c : ℝ} (ha : 0 < a) (hc : 0 < c) {f : ℝ → ℝ}
    (hf : ∀ k, |k| ≤ π → |f k| ≤ a ∧ k^2*|f k| ≤ c) : |∫ k, f k ∂brillouin| ≤ √(a*c) := by
  obtain ⟨r,hr⟩ : ∃ r, r = √(a/c) := ⟨_,rfl⟩
  have hr₀ : 0 < r := by rw [hr]; positivity
  have hr₁ : r^2 = a/c := by rw [hr,Real.sq_sqrt (by positivity)]
  obtain ⟨g,hg⟩ : ∃ g : ℝ → ℝ, g = fun k => 2*a*(1+(r*k)^2)⁻¹ := ⟨_,rfl⟩
  have hg₀ (k : ℝ) : 0 ≤ g k := by rw [hg]; positivity
  have hgi : Integrable g := by
    rw [hg]
    exact (integrable_inv_one_add_sq.comp_mul_left' hr₀.ne').const_mul _
  have hgI : ∫ k, g k = 2*π*√(a*c) := by
    rw [hg,integral_const_mul,Measure.integral_comp_mul_left (fun x : ℝ => (1+x^2)⁻¹),
      integral_univ_inv_one_add_sq,abs_of_pos (inv_pos.mpr hr₀),smul_eq_mul]
    have h₁ : a*r⁻¹ = √(a*c) := by
      rw [← div_eq_mul_inv,div_eq_iff hr₀.ne',hr,← Real.sqrt_mul (by positivity),
        show a*c*(a/c) = a^2 by field_simp,Real.sqrt_sq ha.le]
    calc _ = 2*π*(a*r⁻¹) := by ring
      _ = _ := by rw [h₁]
  have hle : ∀ᵐ k ∂brillouin, ‖f k‖ ≤ g k := by
    filter_upwards [ae_brillouin] with k hk
    obtain ⟨h₁,h₂⟩ := hf k hk.2
    rw [Real.norm_eq_abs,hg]
    simp only
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_pow,hr₁]
    have h₃ : a/c*(k^2*|f k|) ≤ a/c*c := mul_le_mul_of_nonneg_left h₂ (by positivity)
    rw [div_mul_cancel₀ _ hc.ne'] at h₃
    linarith
  have hgb : Integrable g brillouin := hgi.integrableOn.smul_measure ENNReal.ofReal_ne_top
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hgb hle).trans ?_
  have h₁ : ∫ k, g k ∂brillouin = (2*π)⁻¹*∫ k in Ioc (-π) π, g k := by
    rw [brillouin,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  rw [h₁,inv_mul_le_iff₀ (by positivity),← hgI]
  exact setIntegral_le_integral hgi (ae_of_all _ hg₀)

lemma square_momentum {k : ℝ} (hk : |k| ≤ π) : k^2 ≤ (π^2/4)*Dk k^2 := by
  have h := pow_le_pow_left₀ (by positivity) (Dk_ge_abs_jordan hk) 2
  rw [mul_pow,sq_abs,div_pow] at h
  calc k^2 = (π^2/4)*(2^2/π^2*k^2) := by field_simp; ring
    _ ≤ _ := by gcongr

/-- The momentum average of the profile on the scale of the time `T^(3/2)`. -/
lemma profile_average (hi : Integrable G) (he : Function.Even G) (hG₂ : ∀ p, p^2*|G p| ≤ 2)
    {T : ℝ} (hT : 0 < T) :
    |(∫ k, 2*T^2*G (k*T) ∂brillouin) - momentCoefficient G 1*T| ≤ 4 := by
  have hs : Integrable fun k => 2*T^2*G (k*T) := (hi.comp_mul_right' hT.ne').const_mul _
  have h₁ : ∫ k, 2*T^2*G (k*T) ∂brillouin = (2*π)⁻¹*∫ k in Ioc (-π) π, 2*T^2*G (k*T) := by
    rw [brillouin,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  have h₂ : ∫ k, 2*T^2*G (k*T) = 2*π*(momentCoefficient G 1*T) := by
    rw [integral_const_mul,Measure.integral_comp_mul_right,abs_of_pos (inv_pos.mpr hT),smul_eq_mul,
      ← Step.gamma_origin he,gamma_eq]
    simp only [zero_mul,cos_zero,one_mul]
    field_simp
  have h₃ := integral_add_compl (measurableSet_Ioc (a := -π) (b := π)) hs
  have h₄ : |∫ k in (Ioc (-π) π)ᶜ, 2*T^2*G (k*T)| ≤ 8*π := by
    have h₅ : Integrable fun k : ℝ => 8*(1+k^2)⁻¹ := integrable_inv_one_add_sq.const_mul _
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le h₅.integrableOn ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with k hk
      have h₆ : 1 ≤ k^2 := by
        have h₇ : π ≤ |k| := by
          by_contra h₇
          have h₈ := abs_lt.mp (not_le.mp h₇)
          exact hk ⟨h₈.1,h₈.2.le⟩
        rw [← sq_abs]
        exact one_le_pow₀ (by linarith [pi_gt_three])
      have h₇ := hG₂ (k*T)
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*T^2),← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      have h₈ : 0 ≤ T^2*|G (k*T)| := by positivity
      calc _ = 2*(T^2*|G (k*T)|)*(1+k^2) := by ring
        _ ≤ 2*(T^2*|G (k*T)|)*(2*k^2) := by gcongr; linarith
        _ = 4*((k*T)^2*|G (k*T)|) := by ring
        _ ≤ _ := by linarith
    · refine (setIntegral_le_integral h₅ (ae_of_all _ fun k => by positivity)).trans_eq ?_
      rw [integral_const_mul,integral_univ_inv_one_add_sq]
  have h₅ : (∫ k, 2*T^2*G (k*T) ∂brillouin) - momentCoefficient G 1*T =
      -((2*π)⁻¹*∫ k in (Ioc (-π) π)ᶜ, 2*T^2*G (k*T)) := by
    rw [h₁,eq_sub_of_add_eq h₃,h₂]; field_simp; ring
  rw [h₅,abs_neg,abs_mul,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity)]
  linarith

/-- **The variance of the integrated current through one bond.** It is a multiple of the power `2/3`
of the time, with a power saving in the error. -/
theorem Spectrum.HasRate.averaged_variance (h : X.HasRate G) (hW : ThermalCurrent.Weak X.I)
    (hG : ∀ p, |G p| ≤ A) (hi : Integrable G) (he : Function.Even G)
    (hG₂ : ∀ p, p^2*|G p| ≤ 2) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1/4 ∧ ∀ s : ℝ, 0 ≤ s →
      |(∫ ω, fejer s ω ∂X.averaged) - momentCoefficient G 1*s^(2/3:ℝ)| ≤ C*(1+s^(2/3-δ)) := by
  obtain ⟨δ,B,_,hc⟩ := h.current hG one_pos
  have hδ := hc.delta_pos
  have hδ' := hc.delta_le
  have hB := hc.const_pos
  obtain ⟨M,hM,hX⟩ := X.currentBound
  obtain ⟨F,hF,hF'⟩ := X.variance_factor
  obtain ⟨c,hc'⟩ : ∃ c, c = π^2/4*F+4 := ⟨_,rfl⟩
  have hc₀ : 0 < c := by rw [hc']; positivity
  have hav (s : ℝ) := X.averaged_integral hW (fejer_continuous s) (C := s^2)
    fun ω => by rw [← Real.norm_eq_abs]; exact fejer_norm s ω
  obtain ⟨m,hm⟩ : ∃ m, m = momentCoefficient G 1 := ⟨_,rfl⟩
  refine ⟨M+|m|+√(B*c)+4,δ/2,by positivity,by positivity,by linarith,fun s hs => ?_⟩
  rw [(hav s).2,← hm]
  rcases le_total s 1 with h₁ | h₁
  · have h₂ : |∫ k, ∫ ω, fejer s ω ∂X.I k ∂brillouin| ≤ M := by
      have h₃ : ∀ᵐ k ∂brillouin, ‖∫ ω, fejer s ω ∂X.I k‖ ≤ M := ae_of_all _ fun k => by
        rw [Real.norm_of_nonneg (integral_nonneg fun ω => fejer_nonneg _ _)]
        refine (integral_mono ((integrable_const (s^2)).mono' (fejer_continuous _).aestronglyMeasurable
          (ae_of_all _ fun w => fejer_norm _ w)) (integrable_const _) (fejer_le_sq s)).trans ?_
        rw [integral_const,smul_eq_mul]
        calc _ ≤ M*1 := mul_le_mul (hX k) (pow_le_one₀ hs h₁) (sq_nonneg _) hM.le
          _ = _ := mul_one _
      have h₄ := norm_integral_le_of_norm_le_const h₃
      rwa [probReal_univ,mul_one,Real.norm_eq_abs] at h₄
    have h₃ : |m*s^(2/3:ℝ)| ≤ |m| := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ s^(2/3:ℝ))]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.rpow_le_one hs h₁ (by norm_num))
    refine (abs_sub _ _).trans ((add_le_add h₂ h₃).trans ?_)
    have h₄ : 0 ≤ s^(2/3-δ/2) := by positivity
    have h₅ : 0 ≤ √(B*c) := by positivity
    nlinarith [abs_nonneg m,mul_nonneg hM.le h₄,mul_nonneg (abs_nonneg m) h₄,mul_nonneg h₅ h₄]
  have hs₀ : 0 < s := by linarith
  obtain ⟨T,hT⟩ : ∃ T, T = s^(2/3:ℝ) := ⟨_,rfl⟩
  have hT₀ : 0 < T := by rw [hT]; positivity
  have hT₂ : T^2 = s^(4/3:ℝ) := by
    rw [hT,← Real.rpow_natCast,← Real.rpow_mul hs]; norm_num
  have hs' : Integrable (fun k => 2*T^2*G (k*T)) brillouin :=
    ((hi.comp_mul_right' hT₀.ne').const_mul _).integrableOn.smul_measure ENNReal.ofReal_ne_top
  have h₂ : |∫ k, ((∫ ω, fejer s ω ∂X.I k) - 2*T^2*G (k*T)) ∂brillouin| ≤
      √(B*c)*s^(2/3-δ/2) := by
    have h₃ : √(B*s^(4/3-δ)*c) = √(B*c)*s^(2/3-δ/2) := by
      rw [show B*s^(4/3-δ)*c = B*c*s^(4/3-δ) by ring,Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow (s^(4/3-δ)),← Real.rpow_mul hs]
      congr 2; ring
    rw [← h₃]
    refine average_bound (by positivity) hc₀ fun k hk => ⟨?_,?_⟩
    · have h₄ := hc.transform k 1 one_pos hk s
      rw [scaled_kernel one_pos,Real.one_rpow,one_mul,Real.one_rpow,Real.one_rpow,div_one,
        abs_of_pos hs₀,div_one,mul_one,kernel_fejer,← hT₂,← hT] at h₄
      exact h₄
    · have h₄ := hF' k s
      have h₅ : k^2*(∫ ω, fejer s ω ∂X.I k) ≤ π^2/4*F := by
        calc _ ≤ (π^2/4*Dk k^2)*X.variance k s :=
              mul_le_mul_of_nonneg_right (square_momentum hk) h₄.1
          _ = π^2/4*(Dk k^2*X.variance k s) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h₄.2 (by positivity)
      have h₆ := hG₂ (k*T)
      calc _ ≤ k^2*(|∫ ω, fejer s ω ∂X.I k| + |2*T^2*G (k*T)|) := by gcongr; exact abs_sub _ _
        _ = k^2*(∫ ω, fejer s ω ∂X.I k) + 2*((k*T)^2*|G (k*T)|) := by
          rw [abs_of_nonneg (integral_nonneg fun ω => fejer_nonneg _ _),abs_mul,
            abs_of_pos (by positivity : 0 < 2*T^2)]
          ring
        _ ≤ c := by rw [hc']; linarith
  rw [integral_sub (hav s).1 hs'] at h₂
  have h₃ := profile_average hi he hG₂ hT₀
  rw [← hm] at h₃
  rw [← hT]
  refine (abs_sub_le _ _ _).trans ((add_le_add h₂ h₃).trans ?_)
  have h₄ : 0 ≤ s^(2/3-δ/2) := by positivity
  have h₅ : 0 ≤ √(B*c) := by positivity
  nlinarith [abs_nonneg m,mul_nonneg hM.le h₄,mul_nonneg (abs_nonneg m) h₄]

/-- **The asymmetry of the current through one bond** is a linear function of the time up to an error
that grows more slowly than the power `2/3`. -/
theorem Spectrum.HasSine.averaged_odd (h : X.HasSine) (hW : ThermalCurrent.Weak X.I)
    (hW' : ThermalCurrent.Weak X.S) :
    ∃ a C μ : ℝ, 0 < C ∧ 0 < μ ∧ μ < 2/3 ∧ ∀ s : ℝ, 0 ≤ s →
      |(∫ ω, oddKernel s ω ∂X.averaged) - a*s| ≤ C*(1+s^μ) := by
  obtain ⟨ν,K,hν,hν',hK,h⟩ := h
  obtain ⟨M,hM,hX⟩ := X.currentBound
  obtain ⟨F,hF⟩ := X.spinBound
  have hF₀ : 0 ≤ F := measureReal_nonneg.trans (hF 0)
  have hav (s : ℝ) := X.averaged_integral hW (oddKernel_continuous s) (C := s^2)
    fun ω => oddKernel_norm s ω
  obtain ⟨σ,hσ⟩ : ∃ σ : ℝ → ℝ → ℝ, σ = fun s k => 2*(∫ ω, sin (ω*s) ∂X.S k)/Dk k^2 := ⟨_,rfl⟩
  have hσ₁ (s : ℝ) (hs : 1 ≤ s) (k : ℝ) (hk : |k| ≤ π) :
      |σ s k| ≤ 2*K*s^ν ∧ k^2*|σ s k| ≤ π^2/2*(F+1) := by
    have hs₀ : 0 < s := by linarith
    have h₁ := (h k s hk hs).2
    have h₂ : |∫ ω, sin (ω*s) ∂X.S k| ≤ F := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun ω => ?_)).trans ?_
      · exact (Real.norm_eq_abs _).trans_le (abs_sin_le_one _)
      · rw [one_mul]; exact hF k
    rw [hσ]
    simp only
    rcases (Dk_nonneg k).eq_or_lt with h₃ | h₃
    · rw [← h₃,zero_pow two_ne_zero,div_zero,abs_zero,mul_zero]
      constructor <;> positivity
    rw [abs_div,abs_mul,abs_two,abs_of_pos (by positivity : 0 < Dk k^2)]
    constructor
    · rw [div_le_iff₀ (by positivity)]; linarith
    · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      calc _ ≤ (π^2/4*Dk k^2)*(2*(F+1)) := by
            gcongr
            · exact square_momentum hk
            · linarith
        _ = _ := by ring
  have hσ₂ (s : ℝ) (hs : 1 ≤ s) : Integrable (σ s) brillouin := by
    refine (integrable_const (2*K*s^ν)).mono' ?_ (ae_brillouin.mono fun k hk =>
      (Real.norm_eq_abs _).trans_le (hσ₁ s hs k hk.2).1)
    have h₁ : Continuous fun k => ∫ ω, sin (ω*s) ∂X.S k :=
      hW' (BoundedContinuousFunction.ofNormedAddCommGroup (fun ω => sin (ω*s)) (by fun_prop) 1
        fun ω => (Real.norm_eq_abs _).trans_le (abs_sin_le_one _))
    have h₂ : Continuous Dk := by unfold Dk; fun_prop
    rw [hσ]
    exact ((h₁.measurable.const_mul 2).div (h₂.measurable.pow_const 2)).aestronglyMeasurable
  obtain ⟨a,ha⟩ : ∃ a, a = ∫ k, ((∫ ω, oddKernel 1 ω ∂X.I k) + σ 1 k) ∂brillouin := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = π^2/2*(F+1) := ⟨_,rfl⟩
  have hc₀ : 0 < c := by rw [hc]; positivity
  refine ⟨a,M+|a|+√(2*K*c),ν/2,by positivity,by linarith,by linarith,fun s hs => ?_⟩
  rw [(hav s).2]
  have h₅ : 0 ≤ √(2*K*c) := by positivity
  have h₆ : 0 ≤ s^(ν/2) := by positivity
  rcases le_total s 1 with h₁ | h₁
  · have h₂ : |∫ k, ∫ ω, oddKernel s ω ∂X.I k ∂brillouin| ≤ M := by
      have h₃ : ∀ᵐ k ∂brillouin, ‖∫ ω, oddKernel s ω ∂X.I k‖ ≤ M := ae_of_all _ fun k => by
        refine (norm_integral_le_of_norm_le_const (C := s^2) (ae_of_all _ fun ω =>
          (Real.norm_eq_abs _).trans_le (oddKernel_norm s ω))).trans ?_
        calc _ ≤ 1*M := mul_le_mul (pow_le_one₀ hs h₁) (hX k) measureReal_nonneg zero_le_one
          _ = _ := one_mul _
      have h₄ := norm_integral_le_of_norm_le_const h₃
      rwa [probReal_univ,mul_one,Real.norm_eq_abs] at h₄
    have h₃ : |a*s| ≤ |a| := by
      rw [abs_mul,abs_of_nonneg hs]; exact mul_le_of_le_one_right (abs_nonneg _) h₁
    refine (abs_sub _ _).trans ((add_le_add h₂ h₃).trans ?_)
    nlinarith [abs_nonneg a,mul_nonneg hM.le h₆,mul_nonneg (abs_nonneg a) h₆,mul_nonneg h₅ h₆]
  have hs₀ : 0 < s := by linarith
  have h₂ : ∫ k, ∫ ω, oddKernel s ω ∂X.I k ∂brillouin = a*s - ∫ k, σ s k ∂brillouin := by
    have h₃ : ∫ k, ∫ ω, oddKernel s ω ∂X.I k ∂brillouin =
        ∫ k, (((∫ ω, oddKernel 1 ω ∂X.I k) + σ 1 k)*s - σ s k) ∂brillouin := by
      refine integral_congr_ae (ae_brillouin_Dk.mono fun k hk => ?_)
      have h₄ := X.asymmetry_drift k s
      have h₇ := X.asymmetry_drift k 1
      have hD : 0 < Dk k^2 := by positivity
      unfold Spectrum.asymmetry at h₄ h₇
      simp only [hσ]
      obtain ⟨x,hx⟩ : ∃ x, x = ∫ ω, sin (ω*s) ∂X.S k := ⟨_,rfl⟩
      obtain ⟨y,hy⟩ : ∃ y, y = ∫ ω, sin (ω*1) ∂X.S k := ⟨_,rfl⟩
      rw [← hx] at h₄ ⊢
      rw [← hy] at h₇ ⊢
      field_simp
      linear_combination 2*h₄ - 2*s*h₇
    have h₄ : Integrable (fun k => ((∫ ω, oddKernel 1 ω ∂X.I k) + σ 1 k)*s) brillouin :=
      ((hav 1).1.add (hσ₂ 1 le_rfl)).mul_const s
    rw [h₃,integral_sub h₄ (hσ₂ s h₁),integral_mul_const,← ha]
  have h₃ : |∫ k, σ s k ∂brillouin| ≤ √(2*K*c)*s^(ν/2) := by
    have h₄ : √(2*K*s^ν*c) = √(2*K*c)*s^(ν/2) := by
      rw [show 2*K*s^ν*c = 2*K*c*s^ν by ring,Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow (s^ν),← Real.rpow_mul hs]
      congr 2; ring
    rw [← h₄,hc]
    exact average_bound (by positivity) (by positivity) (hσ₁ s h₁)
  rw [h₂,sub_sub_cancel_left,abs_neg]
  refine h₃.trans ?_
  nlinarith [abs_nonneg a,mul_nonneg hM.le h₆,mul_nonneg (abs_nonneg a) h₆]

instance (G : ℝ → ℝ) : SFinite (localLimit G) := by unfold localLimit; infer_instance

/-- The kernels of the averaged spectrum on the scale `v` of the frequency. -/
theorem Spectrum.HasRate.local_comparison (h : X.HasRate G) (hs : X.HasSine)
    (hW : ThermalCurrent.Weak X.I) (hW' : ThermalCurrent.Weak X.S) (hG : ∀ p, |G p| ≤ A)
    (hi : Integrable G) (he : Function.Even G) (hG₂ : ∀ p, p^2*|G p| ≤ 2)
    (hm : 0 < momentCoefficient G 1) :
    ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧ ∀ v : ℝ, 0 < v → v ≤ 1 → ∃ a : ℝ,
      (∀ t, |(∫ y, fejer t y ∂rescaledLocal X.averaged v) - ∫ y, fejer t y ∂localLimit G| ≤
        D*v^δ*(1+t^2)) ∧
      ∀ t, |(∫ y, oddKernel t y ∂rescaledLocal X.averaged v) - a*t| ≤ D*v^δ*(1+t^2) := by
  obtain ⟨C₁,δ,hC₁,hδ,hδ',h₁⟩ := h.averaged_variance hW hG hi he hG₂
  obtain ⟨a,C₂,μ,hC₂,hμ,hμ',h₂⟩ := hs.averaged_odd hW hW'
  -- a power of the frequency times a power of the time
  have hp {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 2/3) {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1) (t : ℝ) :
      v^(2/3:ℝ)*(1+(|t|/v)^p) ≤ 2*v^(2/3-p)*(1+t^2) := by
    have h₃ : v^(2/3:ℝ) ≤ v^(2/3-p) := Real.rpow_le_rpow_of_exponent_ge hv hv' (by linarith)
    have h₄ : v^(2/3:ℝ)*(|t|/v)^p = v^(2/3-p)*|t|^p := by
      rw [Real.div_rpow (abs_nonneg t) hv.le,Real.rpow_sub hv]; field_simp
    have h₅ := rpow_quadratic hp (by linarith) t
    have h₆ : 0 < v^(2/3-p) := by positivity
    rw [mul_add,mul_one,h₄]
    nlinarith [mul_le_mul_of_nonneg_left h₅ h₆.le,mul_nonneg h₆.le (sq_nonneg t)]
  have hlocal {v : ℝ} (hv : 0 < v) {g : ℝ → ℝ} :
      ∫ y, g y ∂rescaledLocal X.averaged v = v^(-2/3:ℝ)*∫ y, g y ∂rescaled X.averaged v := by
    rw [rescaledLocal,integral_smul_measure,smul_eq_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hv.le _)]
  have hpow {v : ℝ} (hv : 0 < v) (x : ℝ) : v^(-2/3:ℝ)*(v^(4/3:ℝ)*x) = v^(2/3:ℝ)*x := by
    rw [← mul_assoc,← Real.rpow_add hv]; norm_num
  refine ⟨2*C₁+2*C₂,min δ (2/3-μ),by positivity,lt_min hδ (by linarith),fun v hv hv' =>
    ⟨a*v^(-1/3:ℝ),fun t => ?_,fun t => ?_⟩⟩
  · rw [← kernel_fejer,← kernel_fejer,hlocal hv,scaled_kernel hv,hpow hv,kernel_fejer,
      local_limit_kernel hm]
    have h₃ : momentCoefficient G 1*|t|^(2/3:ℝ) =
        v^(2/3:ℝ)*(momentCoefficient G 1*(|t|/v)^(2/3:ℝ)) := by
      rw [Real.div_rpow (abs_nonneg t) hv.le]; field_simp
    rw [h₃,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < v^(2/3:ℝ))]
    have h₄ := hp (p := 2/3-δ) (by linarith) (by linarith) hv hv' t
    rw [sub_sub_cancel] at h₄
    have h₅ : v^δ ≤ v^min δ (2/3-μ) := Real.rpow_le_rpow_of_exponent_ge hv hv' (min_le_left _ _)
    calc _ ≤ v^(2/3:ℝ)*(C₁*(1+(|t|/v)^(2/3-δ))) :=
          mul_le_mul_of_nonneg_left (h₁ _ (by positivity)) (by positivity)
      _ = C₁*(v^(2/3:ℝ)*(1+(|t|/v)^(2/3-δ))) := by ring
      _ ≤ C₁*(2*v^δ*(1+t^2)) := mul_le_mul_of_nonneg_left h₄ hC₁.le
      _ = 2*C₁*v^δ*(1+t^2) := by ring
      _ ≤ _ := by gcongr; linarith
  · rw [hlocal hv,scaled_odd hv,hpow hv]
    have h₃ : a*v^(-1/3:ℝ)*t = v^(2/3:ℝ)*(a*(t/v)) := by
      have h₄ : v^(2/3:ℝ) = v^(-1/3:ℝ)*v := by
        nth_rewrite 3 [← Real.rpow_one v]
        rw [← Real.rpow_add hv]; norm_num
      rw [h₄]; field_simp
    have h₄ : |(∫ ω, oddKernel (t/v) ω ∂X.averaged) - a*(t/v)| ≤ C₂*(1+(|t|/v)^μ) := by
      rcases le_total 0 t with h₅ | h₅
      · rw [abs_of_nonneg h₅]; exact h₂ _ (by positivity)
      · have h₆ := h₂ (-t/v) (div_nonneg (neg_nonneg.mpr h₅) hv.le)
        rw [neg_div] at h₆
        simp only [oddKernel_time] at h₆
        rw [integral_neg,mul_neg,← neg_sub',abs_neg,← neg_div] at h₆
        rwa [abs_of_nonpos h₅]
    have h₅ := hp hμ.le hμ'.le hv hv' t
    have h₆ : v^(2/3-μ) ≤ v^min δ (2/3-μ) :=
      Real.rpow_le_rpow_of_exponent_ge hv hv' (min_le_right _ _)
    rw [h₃,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < v^(2/3:ℝ))]
    calc _ ≤ v^(2/3:ℝ)*(C₂*(1+(|t|/v)^μ)) := mul_le_mul_of_nonneg_left h₄ (by positivity)
      _ = C₂*(v^(2/3:ℝ)*(1+(|t|/v)^μ)) := by ring
      _ ≤ C₂*(2*v^(2/3-μ)*(1+t^2)) := mul_le_mul_of_nonneg_left h₅ hC₂.le
      _ = 2*C₂*v^(2/3-μ)*(1+t^2) := by ring
      _ ≤ _ := by gcongr; linarith

/-- **The averaged current spectrum for smooth tests**, with a power of the frequency as the error. -/
theorem Spectrum.HasRate.local_rate (h : X.HasRate G) (hs : X.HasSine)
    (hW : ThermalCurrent.Weak X.I) (hW' : ThermalCurrent.Weak X.S) (hG : ∀ p, |G p| ≤ A)
    (hi : Integrable G) (he : Function.Even G) (hG₂ : ∀ p, p^2*|G p| ≤ 2)
    (hm : 0 < momentCoefficient G 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ {f : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v → v ≤ 1 →
        |v^(-4/3:ℝ)*(∫ ω, f (ω/v) ∂X.averaged) - ∫ y, f y ∂localLimit G| ≤ C*v^η := by
  have := X.averaged_finite hW
  obtain ⟨D,δ,hD,hδ,hc⟩ := h.local_comparison hs hW hW' hG hi he hG₂ hm
  refine ⟨δ,hδ,fun {f} hf hfc => ?_⟩
  obtain ⟨C,hC,hcomp⟩ := smooth_comparison hf hfc
  refine ⟨C*D,by positivity,fun v hv hv' => ?_⟩
  obtain ⟨a,h₁,h₂⟩ := hc v hv hv'
  rw [← rescaledLocal_integral hv f hf.continuous.measurable,mul_assoc]
  exact hcomp _ _ (local_limit_bound hm) (by positivity) h₁ h₂

/-- **The limit of the averaged current spectrum**, for continuous tests with compact support. -/
theorem Spectrum.HasRate.local_limit (h : X.HasRate G) (hs : X.HasSine)
    (hW : ThermalCurrent.Weak X.I) (hW' : ThermalCurrent.Weak X.S) (hG : ∀ p, |G p| ≤ A)
    (hi : Integrable G) (he : Function.Even G) (hG₂ : ∀ p, p^2*|G p| ≤ 2)
    (hm : 0 < momentCoefficient G 1) {f : ℝ → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    Tendsto (fun v : ℝ => v^(-4/3:ℝ)*(∫ ω, f (ω/v) ∂X.averaged)) (𝓝[>] 0)
      (𝓝 (∫ y, f y ∂localLimit G)) := by
  have := X.averaged_finite hW
  obtain ⟨D,δ,hD,hδ,hc⟩ := h.local_comparison hs hW hW' hG hi he hG₂ hm
  choose! a ha using hc
  have hev : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v ∧ v ≤ 1 := eventually_small tendsto_id
  have hsm (ε : ℝ) (hε : 0 < ε) : ∀ᶠ v : ℝ in 𝓝[>] 0, D*v^δ ≤ ε := by
    have hh := (power_small tendsto_id hδ).const_mul D
    rw [mul_zero] at hh
    exact hh.eventually_le_const hε
  have hlim := continuous_comparison (μ := fun v => rescaledLocal X.averaged v)
    (ν := fun _ => localLimit G) hm.le a hf hfc (Eventually.of_forall fun _ => local_limit_bound hm)
    (fun ε hε => by
      filter_upwards [hev,hsm ε hε] with v hv hv' t
      exact ((ha v hv.1 hv.2).1 t).trans (mul_le_mul_of_nonneg_right hv' (by positivity)))
    fun ε hε => by
      filter_upwards [hev,hsm ε hε] with v hv hv' t
      exact ((ha v hv.1 hv.2).2 t).trans (mul_le_mul_of_nonneg_right hv' (by positivity))
  refine (tendsto_sub_nhds_zero_iff.mp hlim).congr' ?_
  filter_upwards [hev] with v hv
  exact rescaledLocal_integral hv.1 f hf.measurable

end Kpz.ThermalTransport
