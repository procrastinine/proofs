import Kpz.ThermalTransport.CurrentVariance
import Kpz.ThermalTransport.Symmetry
import Kpz.ThermalTransport.Spatial
import Kpz.Transport.BondFourier

/-!
# Lower bounds for spatial moments from the variance of a packet

The variance of the integrated current, averaged over the momenta with the squared Fourier
transform of a packet, is at most a multiple of a spatial moment. The factor is the bound
for the transform relative to the power of the momentum in the formula for the moment.
-/

noncomputable section

open MeasureTheory Set Kpz.Transport

namespace Kpz.ThermalTransport

namespace Spectrum
variable (X : Spectrum)

lemma symm_departure (k t : ℝ) :
    X.symm.departure k t = (X.departure k t + X.departure (-k) t)/2 := by
  have hi (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (fun ω : ℝ => 1 - Real.cos (ω*t)) μ :=
    (integrable_const (2:ℝ)).mono' (by fun_prop) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
      linarith [Real.neg_one_le_cos (ω*t)])
  change ∫ ω : ℝ, 1 - Real.cos (ω*t) ∂symmetrize X.S k = _
  rw [symmetrize,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by norm_num),
    integral_add_measure (hi _) (hi _),integral_map measurable_neg.aemeasurable (by fun_prop)]
  simp only [neg_mul,Real.cos_neg]
  unfold departure
  ring

lemma variance_departure {k : ℝ} (hk : 0 < |k|) (hk' : |k| ≤ Real.pi) (t : ℝ) :
    X.variance k t ≤ Real.pi^2/(2*k^2)*X.departure k t := by
  have h₁ := X.departure_variance k t
  have h₂ := pow_le_pow_left₀ (by positivity) (Dk_ge_abs_jordan hk') 2
  have h₃ := X.variance_nonneg k t
  have hk₀ : 0 < k^2 := by rw [← sq_abs]; positivity
  have hk₁ : k ≠ 0 := abs_pos.mp hk
  have h₄ : (2/Real.pi*|k|)^2 = 4*k^2/Real.pi^2 := by rw [mul_pow,sq_abs]; ring
  rw [h₄] at h₂
  have h₅ := Real.pi_pos
  rw [h₁]
  calc X.variance k t = Real.pi^2/(2*k^2)*(4*k^2/Real.pi^2/2*X.variance k t) := by field_simp; ring
    _ ≤ _ := by gcongr

end Spectrum

/-- **A lower bound for a spatial moment from the variance of a packet.** -/
theorem Correlation.moment_packet (Y : Correlation) {X : Spectrum} (hf : Y.HasTransform X.symm.S)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ' : ℓ < 2) {m : ℕ} [NeZero m] {F t : ℝ} (hF : 0 ≤ F) {g : ℝ → ℝ}
    (hg : Continuous g) (hX : Continuous fun k => X.variance k t)
    (h : ∀ k, 0 < |k| → |k| ≤ Real.pi → g k ≤ F*|k|^(1-ℓ)) :
    ∫ k in (-Real.pi)..Real.pi, g k*X.variance (k/m) t ≤
      Real.pi^2*m^3*F*(momentNormalizer ℓ*Y.moment ℓ t) := by
  have hπ := Real.pi_pos
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  obtain ⟨G,hG⟩ : ∃ G : ℝ → ℝ, G = fun k => X.symm.departure k t*weight ℓ k := ⟨_,rfl⟩
  have hG₀ (k : ℝ) : 0 ≤ G k := by
    rw [hG]; exact mul_nonneg (X.symm.departure_nonneg k t) (weight_nonneg ℓ k)
  have hGi : IntegrableOn G (Ioi 0) := by
    rw [hG]; exact Y.integrable_moment_kernel hf hℓ hℓ' t
  have hGm : IntegrableOn (fun k => G ((m:ℝ)⁻¹*k)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff G 0 (inv_pos.mpr hm),mul_zero]
    exact hGi
  have hc : Continuous fun k => g k*X.variance (k/m) t :=
    hg.mul (hX.comp (continuous_id.div_const _))
  have hpoint (k : ℝ) (hk : k ∈ Ioc (0:ℝ) Real.pi) :
      g (-k)*X.variance (-k/m) t + g k*X.variance (k/m) t ≤ Real.pi^2*m^2*F*G ((m:ℝ)⁻¹*k) := by
    have hk₀ : 0 < k := hk.1
    have hkm : 0 < k/m := by positivity
    have hkm' : k/m ≤ Real.pi := (div_le_self hk₀.le hm₁).trans hk.2
    have h₁ := h k (by rwa [abs_of_pos hk₀]) (by rw [abs_of_pos hk₀]; exact hk.2)
    have h₂ := h (-k) (by rwa [abs_neg,abs_of_pos hk₀]) (by rw [abs_neg,abs_of_pos hk₀]; exact hk.2)
    rw [abs_neg] at h₂
    rw [abs_of_pos hk₀] at h₁ h₂
    have h₃ := X.variance_departure (k := k/m) (by rwa [abs_of_pos hkm]) (by rwa [abs_of_pos hkm]) t
    have h₄ := X.variance_departure (k := -(k/m)) (by rwa [abs_neg,abs_of_pos hkm])
      (by rwa [abs_neg,abs_of_pos hkm]) t
    rw [neg_sq] at h₄
    have h₅ : 0 ≤ F*k^(1-ℓ) := mul_nonneg hF (Real.rpow_nonneg hk₀.le _)
    have h₆ : X.departure (k/m) t + X.departure (-(k/m)) t = 2*X.symm.departure (k/m) t := by
      rw [X.symm_departure]; ring
    have h₇ : (k:ℝ)^(1-ℓ)/(k/m)^2 ≤ m^2*weight ℓ (k/m) := by
      rw [weight,abs_of_pos hkm,div_le_iff₀ (by positivity)]
      have h₈ : (k/m)^(-1-ℓ)*(k/m)^2 = (k/m)^(1-ℓ) := by
        rw [← Real.rpow_two,← Real.rpow_add hkm]; congr 1; ring
      rw [mul_assoc,h₈,Real.div_rpow hk₀.le hm.le,← mul_div_assoc,le_div_iff₀ (by positivity)]
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hm₁ (by linarith)
    have h₉ := X.symm.departure_nonneg (k/m) t
    rw [neg_div]
    calc _ ≤ (F*k^(1-ℓ))*(Real.pi^2/(2*(k/m)^2)*X.departure (-(k/m)) t) +
          (F*k^(1-ℓ))*(Real.pi^2/(2*(k/m)^2)*X.departure (k/m) t) :=
          add_le_add (mul_le_mul h₂ h₄ (X.variance_nonneg _ _) h₅)
            (mul_le_mul h₁ h₃ (X.variance_nonneg _ _) h₅)
      _ = Real.pi^2*F*((k:ℝ)^(1-ℓ)/(k/m)^2)*
          ((X.departure (k/m) t + X.departure (-(k/m)) t)/2) := by ring
      _ = Real.pi^2*F*((k:ℝ)^(1-ℓ)/(k/m)^2)*X.symm.departure (k/m) t := by rw [h₆]; ring
      _ ≤ Real.pi^2*F*(m^2*weight ℓ (k/m))*X.symm.departure (k/m) t := by gcongr
      _ = _ := by rw [hG,← div_eq_inv_mul]; ring
  have hsplit : ∫ k in (-Real.pi)..Real.pi, g k*X.variance (k/m) t =
      ∫ k in (0:ℝ)..Real.pi, (g (-k)*X.variance (-k/m) t + g k*X.variance (k/m) t) := by
    have hc' : Continuous fun k => g (-k)*X.variance (-k/m) t := hc.comp continuous_neg
    rw [intervalIntegral.integral_add (hc'.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
      intervalIntegral.integral_comp_neg (fun k => g k*X.variance (k/m) t),neg_zero,
      intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)]
  have hsub : Ioc (0:ℝ) Real.pi ⊆ Ioi 0 := fun k hk => hk.1
  rw [hsplit,intervalIntegral.integral_of_le hπ.le]
  have hc' : Continuous fun k => g (-k)*X.variance (-k/m) t := hc.comp continuous_neg
  calc _ ≤ ∫ k in Ioc 0 Real.pi, Real.pi^2*m^2*F*G ((m:ℝ)⁻¹*k) :=
        setIntegral_mono_on ((hc'.add hc).integrableOn_Ioc)
          ((hGm.mono_set hsub).const_mul _) measurableSet_Ioc hpoint
    _ ≤ ∫ k in Ioi 0, Real.pi^2*m^2*F*G ((m:ℝ)⁻¹*k) :=
        setIntegral_mono_set (hGm.const_mul _) (ae_of_all _ fun k => by
          have := hG₀ ((m:ℝ)⁻¹*k); positivity) (ae_of_all _ fun _ h => hsub h)
    _ = Real.pi^2*m^2*F*(m*∫ k in Ioi 0, G k) := by
        rw [integral_const_mul,integral_comp_mul_left_Ioi G 0 (inv_pos.mpr hm),mul_zero,inv_inv,
          smul_eq_mul]
    _ = _ := by
        rw [Y.moment_formula hf hℓ hℓ',hG]; ring

end Kpz.ThermalTransport
