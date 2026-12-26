import Kpz.ThermalTransport.CurrentVariance
import Kpz.ThermalTransport.GaussCorrelation
import Kpz.Profile.WaveMoments

/-!
# Consequences of a uniform estimate for the variance

Suppose that the variance of the integrated current at the time `N³` and at the momentum `p/N²` is
`2N⁴ G(p)` up to a relative error that is a power of `N`, uniformly over the Brillouin zone. The
estimate is multiplied by the square of the momentum factor. The error of the change of the
correlation function is then small near the momentum zero, and it is bounded elsewhere. It follows
that the characteristic function converges with a rate which contains the square of the momentum,
and that the spatial moments of the orders `0 < ℓ ≤ 2` converge with a power of the time as the rate.
-/

noncomputable section

open MeasureTheory Real Filter Set
open scoped Topology

namespace Kpz.ThermalTransport
open Kpz.Fibre Kpz.Transport Kpz.Profile

/-- The variance at the time `N³` and on the momentum scale `1/N²` tends to the function `G`
uniformly over the Brillouin zone, with a power of `N` as the rate. -/
def Spectrum.HasRate (X : Spectrum) (G : ℝ → ℝ) : Prop :=
  ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ᶠ N : ℝ in atTop, ∀ p : ℝ, |p| ≤ π*N^2 →
    |X.variance (p/N^2) (N^3)/(2*N^4) - G p| ≤ K*N^(-η)

/-- The variance times the square of the momentum factor is bounded in the time and in the
momentum. -/
lemma Spectrum.variance_factor (X : Spectrum) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k t, 0 ≤ X.variance k t ∧ Dk k^2*X.variance k t ≤ A := by
  obtain ⟨B,hB⟩ := X.spinBound
  have hB₀ : 0 ≤ B := measureReal_nonneg.trans (hB 0)
  refine ⟨4*B,by positivity,fun k t => ⟨X.variance_nonneg k t,?_⟩⟩
  have h₁ : X.departure k t ≤ 2*B := by
    have h₂ : X.departure k t ≤ ∫ _, (2:ℝ) ∂X.S k := by
      refine integral_mono_of_nonneg (ae_of_all _ fun ω => ?_) (integrable_const _)
        (ae_of_all _ fun ω => ?_)
      · exact sub_nonneg.mpr (Real.cos_le_one _)
      · change 1 - Real.cos (ω*t) ≤ 2
        linarith [Real.neg_one_le_cos (ω*t)]
    rw [integral_const,smul_eq_mul] at h₂
    linarith [hB k]
  rw [X.departure_variance] at h₁
  linarith

variable {X : Spectrum} {Y : Correlation} {G : ℝ → ℝ} {C : ℝ}

/-- The error of the departure is at most a multiple of the square of the momentum, and it is
bounded. -/
lemma Spectrum.HasRate.departure (h : X.HasRate G) (hG : ∀ p, p^2*|G p| ≤ C) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ᶠ N : ℝ in atTop, ∀ p : ℝ,
      |X.departure (p/N^2) (N^3) - p^2*G p| ≤ K*min ((N^(-η)*p)^2) 2 := by
  obtain ⟨η,K,hη,hK,h⟩ := h
  obtain ⟨A,hA,hX⟩ := X.variance_factor
  have hC : 0 ≤ C := le_trans (by positivity) (hG 0)
  obtain ⟨σ,hσ⟩ : ∃ σ, σ = min η 4 := ⟨_,rfl⟩
  have hσ₀ : 0 < σ := by rw [hσ]; exact lt_min hη (by norm_num)
  have hσ₁ : σ ≤ η := by rw [hσ]; exact min_le_left _ _
  have hσ₂ : σ ≤ 4 := by rw [hσ]; exact min_le_right _ _
  refine ⟨σ/2,K+A+C,by positivity,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with N h hN p
  have hN₀ : 0 < N := by linarith
  obtain ⟨w,hw⟩ : ∃ w, w = N^(-σ) := ⟨_,rfl⟩
  have hw₀ : 0 < w := by rw [hw]; positivity
  have hw₁ : N^(-η) ≤ w := by
    rw [hw]; exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hw₂ : 1/N^4 ≤ w := by
    rw [hw,one_div,← Real.rpow_natCast,← Real.rpow_neg hN₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by push_cast; linarith)
  have hsq : (N^(-(σ/2))*p)^2 = p^2*w := by
    rw [mul_pow,hw,← Real.rpow_mul_natCast hN₀.le,mul_comm]
    congr 2; push_cast; ring
  rw [hsq]
  obtain ⟨V,hV⟩ : ∃ V, V = X.variance (p/N^2) (N^3) := ⟨_,rfl⟩
  obtain ⟨D,hD⟩ : ∃ D, D = Dk (p/N^2)^2 := ⟨_,rfl⟩
  have hD₀ : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨h₁,h₂⟩ := hX (p/N^2) (N^3)
  rw [← hV] at h₁ h₂
  rw [← hD] at h₂
  rw [X.departure_variance,← hV,← hD]
  have hp := hG p
  have hb : |D/2*V - p^2*G p| ≤ A/2 + C := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (by positivity)]; linarith
    · rwa [abs_mul,abs_of_nonneg (sq_nonneg p)]
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ K+A+C)]
  refine le_min ?_ (hb.trans (by linarith))
  rcases le_or_gt |p| (π*N^2) with hz | hz
  · have hu := h p hz
    rw [← hV] at hu
    have hD₁ : N^4*D ≤ p^2 := by
      rw [hD]
      apply le_trans (mul_le_mul_of_nonneg_left (Dk_sq_le (p/N^2)) (by positivity))
      field_simp
      exact le_rfl
    have hD₂ : p^2 - N^4*D ≤ p^2*(p^2*(1/N^4)) := by
      calc _ = N^4*((p/N^2)^2 - Dk (p/N^2)^2) := by rw [hD]; field_simp
        _ ≤ N^4*(p/N^2)^4 := by gcongr; exact dispersion_error _
        _ = _ := by field_simp
    have e : D/2*V - p^2*G p = N^4*D*(V/(2*N^4) - G p) - (p^2 - N^4*D)*G p := by
      field_simp; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (N^4*D),abs_mul (p^2 - N^4*D),abs_of_nonneg (by positivity : 0 ≤ N^4*D),
      abs_of_nonneg (sub_nonneg.mpr hD₁)]
    have h₃ : N^4*D*|V/(2*N^4) - G p| ≤ p^2*(K*w) :=
      mul_le_mul hD₁ (hu.trans (mul_le_mul_of_nonneg_left hw₁ hK.le)) (abs_nonneg _)
        (sq_nonneg p)
    have h₄ : (p^2 - N^4*D)*|G p| ≤ p^2*(C*w) := by
      calc _ ≤ p^2*(p^2*(1/N^4))*|G p| := mul_le_mul_of_nonneg_right hD₂ (abs_nonneg _)
        _ = p^2*(p^2*|G p| *(1/N^4)) := by ring
        _ ≤ _ := by gcongr
    have h₅ : 0 ≤ A*(p^2*w) := by positivity
    linarith [show (K+A+C)*(p^2*w) = p^2*(K*w) + A*(p^2*w) + p^2*(C*w) by ring]
  · have h₃ : 1 ≤ p^2*w := by
      have h₄ : N^2 ≤ |p| :=
        le_trans (le_mul_of_one_le_left (sq_nonneg N) (by linarith [pi_gt_three])) hz.le
      have h₅ := pow_le_pow_left₀ (sq_nonneg N) h₄ 2
      rw [sq_abs,← pow_mul] at h₅
      calc 1 = N^4*(1/N^4) := by field_simp
        _ ≤ _ := mul_le_mul h₅ hw₂ (by positivity) (sq_nonneg p)
    refine hb.trans (le_trans ?_ (le_mul_of_one_le_right (by positivity) h₃))
    linarith

/-- **The rate of the fractional moments.** -/
lemma Spectrum.HasRate.moment (h : X.HasRate G) (hf : Y.HasTransform X.S) (hGc : Continuous G)
    (hG₁ : ∀ p, |G p| ≤ C) (hG : ∀ p, p^2*|G p| ≤ C) {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ᶠ t : ℝ in atTop, |Y.moment ℓ t/t^(2*ℓ/3) -
      (∫ p in Ioi 0, p^2*G p*weight ℓ p)/momentNormalizer ℓ| ≤ K*t^(-η) := by
  obtain ⟨η,K,hη,hK,h⟩ := h.departure hG
  have hn := momentNormalizer_pos hℓ hℓ'
  have hC : 0 ≤ C := (abs_nonneg _).trans (hG₁ 0)
  obtain ⟨M,hM⟩ : ∃ M, M = ∫ k in Ioi 0, kernelMajorant ℓ k := ⟨_,rfl⟩
  have hw : Measurable (weight ℓ) := by unfold weight; fun_prop
  have hg : IntegrableOn (fun p => p^2*G p*weight ℓ p) (Ioi 0) := by
    refine ((kernelMajorant_integrable hℓ hℓ').const_mul C).mono'
      (((by fun_prop : Measurable fun p : ℝ => p^2*G p)).mul hw).aestronglyMeasurable ?_
    filter_upwards with p
    rw [norm_eq_abs,abs_mul,abs_of_nonneg (weight_nonneg _ _),kernelMajorant,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (weight_nonneg _ _)
    rw [mul_min_of_nonneg _ _ hC,abs_mul,abs_of_nonneg (sq_nonneg p)]
    refine le_min ?_ ((hG p).trans (by linarith))
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hG₁ p) (sq_nonneg p)
  refine ⟨η*ℓ/3,K*(|M|+1)/momentNormalizer ℓ,by positivity,by positivity,?_⟩
  have hlim := tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)
  filter_upwards [hlim.eventually h,eventually_gt_atTop (0:ℝ)] with t h ht
  rw [scale_cube ht,scale_square ht] at h
  obtain ⟨a,ha⟩ : ∃ a, a = (t^(1/3:ℝ))^(-η) := ⟨_,rfl⟩
  have ha₀ : 0 < a := by rw [ha]; positivity
  rw [← ha] at h
  have hs : 0 < t^(2/3:ℝ) := Real.rpow_pos_of_pos ht _
  have h₁ := Kpz.Profile.StrongLimit.moment_integral_error (B := K) ha₀ hℓ hℓ'
    (f := fun p => X.departure (p/t^(2/3:ℝ)) t*weight ℓ p)
    (((Y.continuous_departure hf t).measurable.comp (measurable_id.div_const _)).mul hw) hg
    (fun p => by
      rw [← sub_mul,abs_mul,abs_of_nonneg (weight_nonneg _ _),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h p) (weight_nonneg _ _))
  rw [Correlation.weight_dilate hs ℓ (fun k => X.departure k t),← Y.moment_formula hf hℓ hℓ',
    ← Real.rpow_mul ht.le,show 2/3*(-ℓ) = -(2*ℓ/3) by ring,Real.rpow_neg ht.le,← hM] at h₁
  have h₂ : Y.moment ℓ t/t^(2*ℓ/3) - (∫ p in Ioi 0, p^2*G p*weight ℓ p)/momentNormalizer ℓ =
      ((t^(2*ℓ/3))⁻¹*(momentNormalizer ℓ*Y.moment ℓ t) - ∫ p in Ioi 0, p^2*G p*weight ℓ p)/
        momentNormalizer ℓ := by field_simp
  have h₃ : a^ℓ = t^(-(η*ℓ/3)) := by
    rw [ha,← Real.rpow_mul ht.le,← Real.rpow_mul ht.le]; congr 1; ring
  rw [h₂,abs_div,abs_of_pos hn,← h₃,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right (h₁.trans ?_) hn.le
  calc _ ≤ K*(a^ℓ*(|M|+1)) := by
        gcongr
        linarith [le_abs_self M]
    _ = _ := by ring

/-- The second moment is the variance at the momentum zero. -/
lemma Correlation.second_variance (hf : Y.HasTransform X.S) {t : ℝ}
    (hc : Continuous fun k => X.variance k t) : Y.moment 2 t = X.variance 0 t := by
  have h₁ : Tendsto (fun k => Dk k^2/k^2) (𝓝[≠] 0) (𝓝 1) := by
    have h₂ : Tendsto (fun k : ℝ => 1 - k^2) (𝓝[≠] 0) (𝓝 1) := by
      have : Continuous fun k : ℝ => 1 - k^2 := by fun_prop
      have h₃ := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using h₃
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₂ tendsto_const_nhds ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with k hk
      have hk' : k ≠ 0 := hk
      rw [le_div_iff₀ (by positivity)]
      linarith [dispersion_error k,show (1-k^2)*k^2 = k^2 - k^4 by ring]
    · filter_upwards with k
      exact div_le_one_of_le₀ (Dk_sq_le k) (sq_nonneg k)
  have h₂ := (h₁.mul ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)).div_const 2
  have h₃ := tendsto_nhds_unique (Y.tendsto_second hf t) (h₂.congr fun k => by
    rw [X.departure_variance]; ring)
  linarith

/-- The rate of the second moment. -/
lemma Spectrum.HasRate.second (h : X.HasRate G) (hf : Y.HasTransform X.S)
    (hc : ∀ t, Continuous fun k => X.variance k t) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ᶠ t : ℝ in atTop,
      |Y.moment 2 t/t^(4/3:ℝ) - 2*G 0| ≤ K*t^(-η) := by
  obtain ⟨η,K,hη,hK,h⟩ := h
  refine ⟨η/3,2*K,by positivity,by positivity,?_⟩
  have hlim := tendsto_rpow_atTop (show (0:ℝ) < 1/3 by norm_num)
  filter_upwards [hlim.eventually h,eventually_gt_atTop (0:ℝ)] with t h ht
  have h₁ := h 0 (by rw [abs_zero]; positivity)
  rw [zero_div,scale_cube ht,scale_fourth ht,scale_rate ht,← Y.second_variance hf (hc t)] at h₁
  rw [show Y.moment 2 t/t^(4/3:ℝ) - 2*G 0 = 2*(Y.moment 2 t/(2*t^(4/3:ℝ)) - G 0) by ring,abs_mul,
    abs_two]
  linarith

/-- The Fourier transform of the two-point function divided by the susceptibility. -/
def Correlation.transform (Y : Correlation) (k t : ℝ) : ℝ :=
  (∑' x : ℤ, cos (k*x)*Y.C t x)/Y.χ

/-- At the time zero the transform is one up to the square of the momentum. -/
lemma Correlation.transform_zero (Y : Correlation) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ k, |Y.transform k 0 - 1| ≤ A*k^2 := by
  have hχ := Y.χ_pos
  have hs : Summable fun x : ℤ => (x:ℝ)^2*|Y.C 0 x| :=
    (Y.summable 0).of_nonneg_of_le (fun x => by positivity) fun x => by
      rw [add_mul,one_mul]; exact le_add_of_nonneg_left (abs_nonneg _)
  refine ⟨(∑' x : ℤ, (x:ℝ)^2*|Y.C 0 x|)/2/Y.χ,
    by have : 0 ≤ ∑' x : ℤ, (x:ℝ)^2*|Y.C 0 x| := tsum_nonneg fun x => by positivity
       positivity,fun k => ?_⟩
  have h₁ : Y.transform k 0 - 1 = (∑' x : ℤ, (cos (k*x) - 1)*Y.C 0 x)/Y.χ := by
    have h₂ : ∑' x : ℤ, (cos (k*x) - 1)*Y.C 0 x = (∑' x : ℤ, cos (k*x)*Y.C 0 x) - Y.χ := by
      simp only [sub_mul,one_mul]
      exact (Y.summable_cos k 0).tsum_sub (Y.summable_abs 0).of_abs
    rw [h₂,transform]; field_simp
  rw [h₁,abs_div,abs_of_pos hχ,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hχ.le
  have hb (x : ℤ) : ‖(cos (k*x) - 1)*Y.C 0 x‖ ≤ k^2/2*((x:ℝ)^2*|Y.C 0 x|) := by
    have h₂ := cos_le_one (k*x)
    have h₃ := one_sub_sq_div_two_le_cos (x := k*x)
    rw [norm_eq_abs,abs_mul,abs_of_nonpos (by linarith),← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    linarith [show (k*x)^2/2 = k^2/2*(x:ℝ)^2 by ring]
  have h₂ := tsum_of_norm_bounded (hs.mul_left (k^2/2)).hasSum hb
  rw [norm_eq_abs,tsum_mul_left] at h₂
  exact h₂.trans (le_of_eq (by ring))

/-- **The limit of the characteristic function**, at every real momentum. -/
lemma Spectrum.HasRate.response (h : X.HasRate G) (hf : Y.HasTransform X.S)
    (hG : ∀ p, p^2*|G p| ≤ C) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ᶠ N : ℝ in atTop, ∀ p : ℝ,
      |Y.transform (p/N^2) (N^3) - Kpz.Profile.response G p| ≤ K*p^2*N^(-η) := by
  obtain ⟨η,K,hη,hK,h⟩ := h.departure hG
  obtain ⟨A,hA,hY⟩ := Y.transform_zero
  obtain ⟨σ,hσ⟩ : ∃ σ, σ = min (2*η) 4 := ⟨_,rfl⟩
  have hσ₀ : 0 < σ := by rw [hσ]; exact lt_min (by positivity) (by norm_num)
  have hσ₁ : σ ≤ 2*η := by rw [hσ]; exact min_le_left _ _
  have hσ₂ : σ ≤ 4 := by rw [hσ]; exact min_le_right _ _
  refine ⟨σ,A+K,hσ₀,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with N h hN p
  have hN₀ : 0 < N := by linarith
  have h₁ : Y.transform (p/N^2) (N^3) - Kpz.Profile.response G p =
      (Y.transform (p/N^2) 0 - 1) - (X.departure (p/N^2) (N^3) - p^2*G p) := by
    have h₂ : X.departure (p/N^2) (N^3) =
        Y.transform (p/N^2) 0 - Y.transform (p/N^2) (N^3) := by
      have h₃ := hf (p/N^2) 0
      simp only [mul_zero,cos_zero] at h₃
      rw [Spectrum.departure,integral_sub (integrable_const _) (X.integrable_cos _ _),h₃,
        hf (p/N^2) (N^3)]
      rfl
    rw [h₂]; unfold Kpz.Profile.response; ring
  rw [h₁]
  refine (abs_sub _ _).trans ((add_le_add (hY _) ((h p).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hK.le))).trans ?_)
  have h₂ : 1/N^4 ≤ N^(-σ) := by
    rw [one_div,← Real.rpow_natCast,← Real.rpow_neg hN₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by push_cast; linarith)
  have h₃ : (N^(-η))^2 ≤ N^(-σ) := by
    rw [← Real.rpow_mul_natCast hN₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hN (by push_cast; linarith)
  calc _ = A*p^2*(1/N^4) + K*p^2*(N^(-η))^2 := by rw [div_pow,mul_pow]; field_simp
    _ ≤ A*p^2*N^(-σ) + K*p^2*N^(-σ) := by gcongr
    _ = _ := by ring

end Kpz.ThermalTransport
