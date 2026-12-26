import Kpz.ThermalPressure.UniformMoment

/-!
# The correlation function without reflection symmetry

For a flow that is not symmetric under reflections the Fourier transform of the two-point function is
complex. Its imaginary part consists of a drift and of the asymmetry of the current spectrum. The
asymmetry grows more slowly than the variance by a power of the time (`uniform_asymmetry`), and the
drift is of the second order in the momentum. Therefore the imaginary part is small on the scale of
the profile, uniformly in the momentum (`uniform_sine`), and the complex transform has the same limit
as its real part (`strong_estimate`, `strong_response`).
-/

noncomputable section

open MeasureTheory Real Filter Set
open scoped Topology

namespace Kpz.ThermalPressure.Kernel
open Kpz.LaxFamily Kpz.Profile Kpz.Profile.Scatter Kpz.ThermalTransport Kpz.ThermalHierarchy
open Kpz.Yangian Pulse Matrix

variable {n d p m : ℕ} [NeZero d] [NeZero p] [NeZero m] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
  {q : Matrix (Fin d) (Fin d) ℂ} {Γ : ℝ → ℝ} {c : Flows} {β : ℝ} {v : Fin n → ℝ}
  [NeZero (d-1)] (hd₂ : 2 ≤ d) (hΓ : StrongLimit q Γ) (hq : qᴴ = q) (hq₀ : q ≠ 0)
  (hqt : trace q = 0) (hc : Periodic.width c + 1 ≤ m) (hJ : flowTime hS D c β ≠ 0) (hv : v ≠ 0)
include hd₂ hΓ hq hq₀ hqt hJ

/-- **The asymmetry of the current spectrum grows more slowly than the variance**, by a power of the
time and uniformly in the momentum. -/
theorem uniform_asymmetry : ∃ ν K : ℝ, 1 < ν ∧ ν < 4/3 ∧ 0 < K ∧ ∀ k t : ℝ, |k| ≤ π → 1 ≤ t →
    |(siteCharges hS D hc β hv).spectrum.symm.asymmetry k t| ≤ K*t^ν := by
  obtain ⟨η,K,hη,hK,h⟩ := uniform_doubling hS D hd₂ hΓ hq hq₀ hqt hc hJ hv
  obtain ⟨X,hX⟩ : ∃ X, X = (siteCharges hS D hc β hv).spectrum.symm := ⟨_,rfl⟩
  rw [← hX] at h ⊢
  obtain ⟨M,hM,hb⟩ := X.asymmetry_bounded
  obtain ⟨σ,hσ⟩ : ∃ σ, σ = min η (1/2) := ⟨_,rfl⟩
  have hσ₀ : 0 < σ := by rw [hσ]; exact lt_min hη (by norm_num)
  have hσ₁ : σ ≤ η := by rw [hσ]; exact min_le_left _ _
  have hσ₂ : σ ≤ 1/2 := by rw [hσ]; exact min_le_right _ _
  obtain ⟨ν,hν⟩ : ∃ ν, ν = (4-σ)/3 := ⟨_,rfl⟩
  have hν₁ : 1 < ν := by rw [hν]; linarith
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp h
  obtain ⟨n₀,hn₀⟩ : ∃ n, n = max N₀ 1 := ⟨_,rfl⟩
  have hn₁ : 1 ≤ n₀ := by rw [hn₀]; exact le_max_right _ _
  have hq₁ : 0 < 1-(2:ℝ)^(1-ν) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith : 1-ν < 0)
    linarith
  refine ⟨ν,4*(n₀^3)^2*M + 2*K/(1-2^(1-ν)),hν₁,by rw [hν]; linarith,by positivity,
    fun k t hk ht => ?_⟩
  refine Spectrum.growth_of_doubling (a := X.asymmetry k) hν₁ (one_le_pow₀ hn₁) hM (by positivity) (hb k)
    (fun t ht => ?_) ht
  obtain ⟨N,hN⟩ : ∃ N, N = t^(1/3:ℝ) := ⟨_,rfl⟩
  have ht₀ : 0 ≤ t := le_trans (by positivity) ht
  have hN₃ : N^3 = t := by
    rw [hN,← Real.rpow_natCast,← Real.rpow_mul ht₀]; norm_num
  have hnN : n₀ ≤ N := by
    by_contra hlt
    have h₀ : 0 ≤ N := by rw [hN]; positivity
    have := pow_lt_pow_left₀ (not_le.mp hlt) h₀ (by norm_num : 3 ≠ 0)
    linarith
  have hN₁ : 1 ≤ N := hn₁.trans hnN
  have hN₂ : 0 < N := by linarith
  have h₁ := hN₀ N ((by rw [hn₀]; exact le_max_left _ _ : N₀ ≤ n₀).trans hnN) (k*N^2) (by
    rw [abs_mul,abs_of_pos (by positivity : 0 < N^2)]; gcongr)
  rw [mul_div_cancel_right₀ _ (by positivity : N^2 ≠ 0),hN₃,abs_div,
    abs_of_pos (by positivity : 0 < 2*N^4),div_le_iff₀ (by positivity)] at h₁
  change |X.doubling k t| ≤ _
  refine h₁.trans ?_
  have h₂ : N^(-η) ≤ N^(-σ) := Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith)
  have h₃ : t^ν = N^4*N^(-σ) := by
    rw [← hN₃,← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul hN₂.le,← Real.rpow_add hN₂,hν]
    congr 1; push_cast; ring
  rw [h₃]
  calc _ ≤ K*N^(-σ)*(2*N^4) := by gcongr
    _ = _ := by ring

/-- **The imaginary part of the transform at a finite temperature.** It is at most the square of the
momentum factor times a power of the time that is smaller than the one of the variance. -/
theorem uniform_sine : ∃ ν K : ℝ, 1 < ν ∧ ν < 4/3 ∧ 0 < K ∧ ∀ k t : ℝ, |k| ≤ π → 1 ≤ t →
    |((siteCharges hS D hc β hv).correlation.wave k t).im| ≤ K*Dk k^2*t^ν := by
  obtain ⟨ν,K,hν,hν',hK,h⟩ := uniform_asymmetry hS D hd₂ hΓ hq hq₀ hqt hc hJ hv
  obtain ⟨_,C,hC,_⟩ := dilated_bounds hd₂ hΓ hq hq₀ hqt (flowScale hS D c β)
  obtain ⟨η,K',hη,hK',h'⟩ := uniform_profile hS D hd₂ hΓ hq hq₀ hqt hc hJ hv
  have hsine := (siteCharges hS D hc β hv).sine_transform
  simp only [Charge.wave_im]
  obtain ⟨X,hX⟩ : ∃ X, X = (siteCharges hS D hc β hv).spectrum.symm := ⟨_,rfl⟩
  rw [← hX] at h h' hsine ⊢
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  obtain ⟨B,hB,hdrift⟩ := X.drift_quadratic hsine (fun ε hε => by
    have hlim : ∀ᶠ N : ℝ in atTop, 2*(C+K')/ε ≤ N := eventually_ge_atTop _
    obtain ⟨N,hN,hNε,hN₁⟩ := (h'.and (hlim.and (eventually_ge_atTop 1))).exists
    have hN₀ : 0 < N := by linarith
    refine ⟨N^3,by positivity,fun k hk => ?_⟩
    have h₁ := hN (k*N^2) (by
      rw [abs_mul,abs_of_pos (by positivity : 0 < N^2)]; gcongr)
    rw [mul_div_cancel_right₀ _ (by positivity : N^2 ≠ 0)] at h₁
    have h₂ : N^(-η) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN₁ (by linarith)
    have h₃ : X.variance k (N^3)/(2*N^4) ≤ C+K' := by
      have h₄ := (abs_le.mp h₁).2
      have h₅ := (abs_le.mp (hC (k*N^2))).2
      linarith [mul_le_mul_of_nonneg_left h₂ hK'.le]
    rw [div_le_iff₀ (by positivity)] at h₃
    rw [div_le_iff₀ hε] at hNε
    calc _ ≤ (C+K')*(2*N^4) := h₃
      _ = 2*(C+K')*N^4 := by ring
      _ ≤ N*ε*N^4 := by gcongr
      _ = ε*N^5 := by ring
      _ ≤ ε*N^6 := by gcongr; norm_num
      _ = _ := by ring)
  refine ⟨ν,B*(π^2/4)+K/2,hν,hν',by positivity,fun k t hk ht => ?_⟩
  have ht₀ : 0 < t := by linarith
  have h₁ : ∫ ω, sin (ω*t) ∂X.S k = t*(∫ ω, ω ∂X.S k) - Dk k^2/2*X.asymmetry k t := by
    rw [X.asymmetry_drift]; ring
  have h₂ : k^2 ≤ π^2/4*Dk k^2 := by
    have h₃ := pow_le_pow_left₀ (by positivity) (Kpz.Transport.Dk_ge_abs_jordan hk) 2
    rw [mul_pow,div_pow,sq_abs] at h₃
    calc k^2 = π^2/4*(2^2/π^2*k^2) := by field_simp; ring
      _ ≤ _ := by gcongr
  have h₃ : t ≤ t^ν := Real.self_le_rpow_of_one_le ht hν.le
  rw [h₁]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos ht₀,abs_of_nonneg (by positivity : 0 ≤ Dk k^2/2)]
  calc _ ≤ t^ν*(B*(π^2/4*Dk k^2)) + Dk k^2/2*(K*t^ν) := by
        have h₄ := (hdrift k hk).trans (mul_le_mul_of_nonneg_left h₂ hB)
        have h₅ := h k t hk ht
        gcongr
    _ = _ := by ring

/-- **The strong estimate at a finite temperature.** The change of the complex transform of the
two-point function between the times `0` and `N³`, divided by `N⁴` and by the square of the momentum
factor, is the profile of the trace state on the dilated line up to a power of `N`, uniformly over
the whole Brillouin zone. -/
theorem strong_estimate : ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ᶠ N : ℝ in atTop, ∀ p : ℝ, |p| ≤ π*N^2 →
    ‖((siteCharges hS D hc β hv).correlation.wave (p/N^2) 0 -
        (siteCharges hS D hc β hv).correlation.wave (p/N^2) (N^3))/((N^4:ℝ):ℂ) -
      ((Dk (p/N^2)^2*(flowScale hS D c β^2*Γ (flowScale hS D c β*p)):ℝ):ℂ)‖ ≤
        K*Dk (p/N^2)^2*N^(-η) := by
  obtain ⟨ν,K,hν,hν',hK,h⟩ := uniform_sine hS D hd₂ hΓ hq hq₀ hqt hc hJ hv
  obtain ⟨η,K',hη,hK',h'⟩ := uniform_profile hS D hd₂ hΓ hq hq₀ hqt hc hJ hv
  obtain ⟨σ,hσ⟩ : ∃ σ, σ = min η (4-3*ν) := ⟨_,rfl⟩
  have hσ₀ : 0 < σ := by rw [hσ]; exact lt_min hη (by linarith)
  have hσ₁ : σ ≤ η := by rw [hσ]; exact min_le_left _ _
  have hσ₂ : σ ≤ 4-3*ν := by rw [hσ]; exact min_le_right _ _
  refine ⟨σ,K'+K,hσ₀,by positivity,?_⟩
  filter_upwards [h',eventually_ge_atTop 1] with N h' hN p hp
  have hN₀ : 0 < N := by linarith
  have hN₃ : 1 ≤ N^3 := one_le_pow₀ hN
  have hk : |p/N^2| ≤ π := by
    rw [abs_div,abs_of_pos (by positivity : 0 < N^2),div_le_iff₀ (by positivity)]; exact hp
  have h₁ := h (p/N^2) (N^3) hk hN₃
  have h₂ := h' p hp
  obtain ⟨A,hA⟩ : ∃ A, A = siteCharges hS D hc β hv := ⟨_,rfl⟩
  rw [← hA] at h₁ h₂ ⊢
  obtain ⟨k,hkd⟩ : ∃ k, k = p/N^2 := ⟨_,rfl⟩
  rw [← hkd] at h₁ h₂ ⊢
  obtain ⟨g,hg⟩ : ∃ g, g = flowScale hS D c β^2*Γ (flowScale hS D c β*p) := ⟨_,rfl⟩
  rw [← hg] at h₂ ⊢
  have hle {a : ℝ} (h : σ ≤ a) : N^(-a) ≤ N^(-σ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,A.wave_re,A.wave_re]
  have h₃ : (∫ ω, cos (ω*0) ∂A.spectrum.symm.S k) - ∫ ω, cos (ω*N^3) ∂A.spectrum.symm.S k =
      Dk k^2/2*A.spectrum.symm.variance k (N^3) := by
    rw [← Spectrum.departure_variance,Spectrum.departure,
      integral_sub (integrable_const _) (A.spectrum.symm.integrable_cos _ _)]
    simp only [mul_zero,cos_zero]
  have h₄ : (A.correlation.wave k 0).im = 0 := by
    rw [A.wave_im]; simp only [mul_zero,sin_zero,integral_zero]
  rw [h₃,h₄,zero_sub]
  have h₅ : Dk k^2/2*A.spectrum.symm.variance k (N^3)/N^4 - Dk k^2*g =
      Dk k^2*(A.spectrum.symm.variance k (N^3)/(2*N^4) - g) := by field_simp
  have h₆ : (N^3)^ν/N^4 ≤ N^(-σ) := by
    refine le_trans (le_of_eq ?_) (hle hσ₂)
    rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul hN₀.le,← Real.rpow_sub hN₀]
    congr 1; push_cast; ring
  rw [h₅,abs_mul,abs_of_nonneg (sq_nonneg (Dk k)),abs_div,abs_neg,
    abs_of_pos (by positivity : 0 < N^4)]
  calc _ ≤ Dk k^2*(K'*N^(-σ)) + K*Dk k^2*(N^3)^ν/N^4 := by
        have := h₂.trans (mul_le_mul_of_nonneg_left (hle hσ₁) hK'.le)
        gcongr
    _ = Dk k^2*(K'*N^(-σ)) + K*Dk k^2*((N^3)^ν/N^4) := by ring
    _ ≤ Dk k^2*(K'*N^(-σ)) + K*Dk k^2*N^(-σ) := by gcongr
    _ = _ := by ring

/-- **The limit of the complex characteristic function at a finite temperature**, with an error of at
most `p²` times a power of `N` for every real `p`. In particular the limit is locally uniform. -/
theorem strong_response : ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ᶠ N : ℝ in atTop, ∀ p : ℝ,
    ‖(siteCharges hS D hc β hv).correlation.wave (p/N^2) (N^3) -
      (Profile.response Γ (flowScale hS D c β*p) : ℂ)‖ ≤ K*p^2*N^(-η) := by
  obtain ⟨ν,K,hν,hν',hK,h⟩ := uniform_sine hS D hd₂ hΓ hq hq₀ hqt hc hJ hv
  obtain ⟨η,K',hη,hK',h'⟩ := uniform_response hS D hd₂ hΓ hq hq₀ hqt hc hJ hv
  obtain ⟨σ,hσ⟩ : ∃ σ, σ = min η (4-3*ν) := ⟨_,rfl⟩
  have hσ₀ : 0 < σ := by rw [hσ]; exact lt_min hη (by linarith)
  have hσ₁ : σ ≤ η := by rw [hσ]; exact min_le_left _ _
  have hσ₂ : σ ≤ 4-3*ν := by rw [hσ]; exact min_le_right _ _
  obtain ⟨A,hA⟩ : ∃ A, A = siteCharges hS D hc β hv := ⟨_,rfl⟩
  rw [← hA] at h h' ⊢
  obtain ⟨B,hB⟩ := A.spectrum.symm.spinBound
  have hB₀ : 0 ≤ B := measureReal_nonneg.trans (hB 0)
  refine ⟨σ,K'+(K+B),hσ₀,by positivity,?_⟩
  filter_upwards [h',eventually_ge_atTop 1] with N h' hN p
  have hN₀ : 0 < N := by linarith
  have hN₃ : 1 ≤ N^3 := one_le_pow₀ hN
  have h₂ := h' p
  have hle {a : ℝ} (h : σ ≤ a) : N^(-a) ≤ N^(-σ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have him : |(A.correlation.wave (p/N^2) (N^3)).im| ≤ (K+B)*(p/N^2)^2*(N^3)^ν := by
    obtain ⟨k,hk⟩ : ∃ k, k = p/N^2 := ⟨_,rfl⟩
    rw [← hk]
    have h₃ : 1 ≤ (N^3)^ν := Real.one_le_rpow hN₃ (by linarith)
    rcases le_or_gt |k| π with hkπ | hkπ
    · refine (h k (N^3) hkπ hN₃).trans ?_
      have := _root_.Kpz.Dk_sq_le k
      gcongr
      linarith
    · have h₄ : |(A.correlation.wave k (N^3)).im| ≤ B := by
        rw [A.wave_im]
        have h₅ := norm_integral_le_of_norm_le (integrable_const (1:ℝ)) (μ := A.spectrum.symm.S k)
          (ae_of_all _ fun ω => (Real.norm_eq_abs _).trans_le (abs_sin_le_one (ω*N^3)))
        rw [integral_const,smul_eq_mul,mul_one] at h₅
        exact h₅.trans (hB k)
      have h₅ : 1 ≤ k^2 := by
        rw [← sq_abs]; exact one_le_pow₀ (by linarith [pi_gt_three])
      calc _ ≤ B*1*1 := by linarith
        _ ≤ _ := by gcongr; linarith
  have hre : (A.correlation.wave (p/N^2) (N^3)).re = A.correlation.transform (p/N^2) (N^3) := by
    rw [A.wave_re,A.transform]; rfl
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,hre]
  have h₆ : (p/N^2)^2*(N^3)^ν ≤ p^2*N^(-σ) := by
    have h₇ : (N^3)^ν/N^4 ≤ N^(-σ) := by
      refine le_trans (le_of_eq ?_) (hle hσ₂)
      rw [← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul hN₀.le,← Real.rpow_sub hN₀]
      congr 1; push_cast; ring
    calc _ = p^2*((N^3)^ν/N^4) := by rw [div_pow]; ring
      _ ≤ _ := by gcongr
  calc _ ≤ K'*p^2*N^(-σ) + (K+B)*(p^2*N^(-σ)) := by
        refine add_le_add (h₂.trans ?_) (him.trans ?_)
        · have := hle hσ₁
          gcongr
        · rw [mul_assoc]; gcongr
    _ = _ := by ring

end Kpz.ThermalPressure.Kernel
