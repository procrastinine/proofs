import Kpz.ThermalTransport.DetailedBalance
import Kpz.ThermalTransport.CurrentLimits
import Kpz.ThermalTransport.SineTransform
import Kpz.ThermalCells.Averaged

/-!
# From the symmetrized to the original spectra

The estimates for the profile are proved for the symmetrized spectrum of a charge. When the charge
satisfies detailed balance, they also apply to the original spectrum, because the variances and the
asymmetries of the two spectra differ only by an amount that is linear in the time.
-/

noncomputable section

open MeasureTheory Real Filter Set Kpz.Setting
open scoped Topology InnerProductSpace

namespace Kpz.ThermalTransport.Charge
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {E : Equilibrium H} (A : Charge E) {G : ℝ → ℝ}

/-- The total mass of the charge spectrum tends to one at small momenta. -/
theorem mass_limit : Tendsto (fun k => (A.spectrum.S k).real univ) (𝓝[≠] 0) (𝓝 1) := by
  have hχ := A.correlation.χ_pos
  have hm (k : ℝ) : (A.spectrum.S k).real univ = (E.phi A.q A.q k 0).re/A.correlation.χ := by
    have h := congrArg Complex.re (A.spectral_spin k 0)
    rwa [charFun_zero,Complex.ofReal_re,Complex.div_ofReal_re] at h
  have hc : Continuous fun k => E.phi A.q A.q k 0 := by
    unfold Equilibrium.phi
    refine continuous_tsum (fun x => ?_) (E.summable_corr A.spin A.spin 0) fun x k => ?_
    · exact (by unfold ph; fun_prop : Continuous fun k => ph k x).mul continuous_const
    · rw [norm_mul,norm_ph,one_mul]
  have h₀ : (E.phi A.q A.q 0 0).re/A.correlation.χ = 1 := by
    rw [← E.static_sum A.spin,← A.susceptibility,div_self hχ.ne']
  simp only [hm]
  have h₁ := ((Complex.continuous_re.comp hc).div_const A.correlation.χ).tendsto 0
  simp only [Function.comp_apply] at h₁
  rw [h₀] at h₁
  exact h₁.mono_left nhdsWithin_le_nhds

variable {A}

/-- The rate of the convergence to a profile passes to the original spectrum. -/
theorem rate_of_symm (hA : A.spectrum.Balanced) (h : A.spectrum.symm.HasRate G) :
    A.spectrum.HasRate G := by
  obtain ⟨C,hC,hb⟩ := A.variance_balance hA
  obtain ⟨η,K,hη,hK,h⟩ := h
  refine ⟨min η 1,K+C,lt_min hη one_pos,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with N h₁ hN p hp
  have hN₀ : 0 < N := by linarith
  have h₂ := hb (p/N^2) (N^3)
  have h₃ : |A.spectrum.variance (p/N^2) (N^3)/(2*N^4) -
      A.spectrum.symm.variance (p/N^2) (N^3)/(2*N^4)| ≤ C*N^(-min η 1) := by
    rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*N^4),div_le_iff₀ (by positivity)]
    refine h₂.trans ?_
    rw [abs_of_pos (by positivity)]
    have h₄ : N^(-1:ℝ) ≤ N^(-min η 1) :=
      Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg (min_le_right _ _))
    calc C*N^3 = C*N^(-1:ℝ)*N^4 := by rw [Real.rpow_neg_one]; field_simp
      _ ≤ C*N^(-min η 1)*(2*N^4) := by
        gcongr
        linarith [show 0 < N^4 by positivity]
  have h₄ : K*N^(-η) ≤ K*N^(-min η 1) :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg (min_le_left _ _))) hK.le
  calc _ ≤ |A.spectrum.variance (p/N^2) (N^3)/(2*N^4) -
      A.spectrum.symm.variance (p/N^2) (N^3)/(2*N^4)| +
        |A.spectrum.symm.variance (p/N^2) (N^3)/(2*N^4) - G p| := abs_sub_le _ _ _
    _ ≤ C*N^(-min η 1) + K*N^(-min η 1) := add_le_add h₃ ((h₁ p hp).trans h₄)
    _ = _ := by ring

/-- The bounds on the odd part of the spectrum pass to the original spectrum. -/
theorem sine_of_symm (hA : A.spectrum.Balanced)
    (h₁ : ∃ ν K : ℝ, 1 < ν ∧ ν < 4/3 ∧ 0 < K ∧ ∀ k t : ℝ, |k| ≤ π → 1 ≤ t →
      |A.spectrum.symm.asymmetry k t| ≤ K*t^ν)
    (h₂ : ∃ ν K : ℝ, 1 < ν ∧ ν < 4/3 ∧ 0 < K ∧ ∀ k t : ℝ, |k| ≤ π → 1 ≤ t →
      |(A.correlation.wave k t).im| ≤ K*Dk k^2*t^ν) : A.spectrum.HasSine := by
  obtain ⟨C,hC,hb⟩ := A.asymmetry_balance hA
  obtain ⟨C',hC',hb'⟩ := hA
  obtain ⟨ν,K,hν,hν',hK,h₁⟩ := h₁
  obtain ⟨ν',K',hμ,hμ',hK',h₂⟩ := h₂
  refine ⟨max ν ν',K+C+K'+C',hν.le.trans (le_max_left _ _),max_lt hν' hμ',by positivity,
    fun k t hk ht => ?_⟩
  have ht₀ : 0 < t := by linarith
  have hp₁ : t^ν ≤ t^max ν ν' := Real.rpow_le_rpow_of_exponent_le ht (le_max_left _ _)
  have hp₂ : t^ν' ≤ t^max ν ν' := Real.rpow_le_rpow_of_exponent_le ht (le_max_right _ _)
  have hp₃ : t ≤ t^max ν ν' := by
    calc t = t^(1:ℝ) := (Real.rpow_one t).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ht (hν.le.trans (le_max_left _ _))
  have hp : 0 < t^max ν ν' := by positivity
  constructor
  · have h₃ := (abs_sub_abs_le_abs_sub _ _).trans (hb k t)
    have h₄ := h₁ k t hk ht
    rw [abs_of_pos ht₀] at h₃
    calc _ ≤ K*t^ν + C*t := by linarith
      _ ≤ K*t^max ν ν' + C*t^max ν ν' := by gcongr
      _ ≤ _ := by nlinarith [mul_pos hK' hp,mul_nonneg hC' hp.le]
  · have hD := sq_nonneg (Dk k)
    have h₃ := (Complex.abs_im_le_norm _).trans (hb' k t)
    have h₄ (μ : Measure ℝ) : (charFun μ 0).im = 0 := by
      rw [charFun_zero]; exact Complex.ofReal_im _
    simp only [Complex.sub_im,h₄,sub_zero,← integral_sin_eq_im_charFun] at h₃
    have h₅ := h₂ k t hk ht
    rw [A.wave_im] at h₅
    have h₆ := (abs_sub_abs_le_abs_sub _ _).trans h₃
    rw [abs_of_pos ht₀] at h₆
    calc _ ≤ K'*Dk k^2*t^ν' + C'*Dk k^2*t := by linarith
      _ ≤ K'*Dk k^2*t^max ν ν' + C'*Dk k^2*t^max ν ν' := by gcongr
      _ ≤ _ := by
        have h₇ : 0 ≤ Dk k^2*t^max ν ν' := by positivity
        nlinarith [mul_nonneg hK.le h₇,mul_nonneg hC h₇]

/-- A finite first moment of the current gives a modulus of continuity in the momentum. -/
theorem modulus_of_tempered {p : ℕ} (h : ∃ C : ℝ, 0 ≤ C ∧ E.Tempered A.j C p) :
    A.spectrum.HasModulus := by
  obtain ⟨C,hC,h⟩ := h
  have hχ := A.correlation.χ_pos
  refine ⟨2*C/A.correlation.χ,p+2,by positivity,fun k l t ht => ?_⟩
  refine (A.variance_lipschitz hC h k l ht).trans_eq ?_
  ring

end Kpz.ThermalTransport.Charge
