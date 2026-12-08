import Kpz.Transport.BondTail
noncomputable section
open Filter Set Real MeasureTheory Matrix ProbabilityTheory
open scoped Topology ENNReal
namespace Kpz.Transport

open Kpz.Fibre Kpz.Setting Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

instance (hH : qᴴ=q) (h0 : q ≠ 0) (hq : trace q=0) (t : ℝ) : IsFiniteMeasure (bondWeight hH h0 hq t) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal (joint_kernel_integrable hH h0 hq t) (ae_of_all _ fun p => kernT_nonneg t p.2)]
  exact ENNReal.ofReal_ne_top

theorem bondWeight_real (hH : qᴴ=q) (h0 : q ≠ 0) (hq : trace q=0) {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (t : ℝ) :
    (bondWeight hH h0 hq t).real s = ∫ p in s, kernT t p.2 ∂jointCurrent hH h0 hq := by
  rw [Measure.real,bondWeight,withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae (f := fun p : ℝ × ℝ => kernT t p.2) (ae_of_all _ fun p => kernT_nonneg t p.2) ((measurable_kernT t).comp measurable_snd).aestronglyMeasurable).symm

theorem bondWeight_freq (hH : qᴴ=q) (h0 : q ≠ 0) (hq : trace q=0) {s : Set ℝ} (hs : MeasurableSet s) (t : ℝ) :
    (bondWeight hH h0 hq t).real (Prod.snd ⁻¹' s) = ∫ ω in s, kernT t ω ∂localCurrent hH h0 hq := by
  rw [bondWeight_real hH h0 hq (measurable_snd hs),localCurrent,setIntegral_map hs (measurable_kernT t).aestronglyMeasurable measurable_snd.aemeasurable]

theorem bondWeight_wave (hH : qᴴ=q) (h0 : q ≠ 0) (hq : trace q=0) {s : Set ℝ} (hs : MeasurableSet s) (t : ℝ) :
    (bondWeight hH h0 hq t).real (Prod.fst ⁻¹' s) = ∫ k in s, ∫ ω, kernT t ω ∂Ik q k ∂brillouin := by
  rw [bondWeight_real hH h0 hq (measurable_fst hs)]
  have he : Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) := by ext; simp
  rw [he,jointCurrent,Measure.setIntegral_compProd hs MeasurableSet.univ (joint_kernel_integrable hH h0 hq t).integrableOn]
  simp [currentKernel]

theorem brillouin_low (r : ℝ) (hr : 0 ≤ r) : brillouin.real {k : ℝ | |k| ≤ r} ≤ r / π := by
  have he : {k : ℝ | |k| ≤ r} = Icc (-r) r := by ext x; change |x| ≤ r ↔ -r ≤ x ∧ x ≤ r; exact abs_le
  rw [he,Measure.real,brillouin,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),Measure.restrict_apply measurableSet_Icc]
  have hm := ENNReal.toReal_mono (isCompact_Icc.measure_ne_top (μ := volume) : volume (Icc (-r) r) ≠ ∞)
    (measure_mono (inter_subset_left (s := Icc (-r) r) (t := Ioc (-π) π)))
  rw [Real.volume_Icc,ENNReal.toReal_ofReal (by linarith)] at hm
  calc _ ≤ (2*π)⁻¹*(r- -r) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

theorem brillouin_cauchy {r : ℝ} (hr : 0 < r) :
    (∫ k : ℝ, (1+(r⁻¹*k)^2)⁻¹ ∂brillouin) ≤ r/2 := by
  rw [brillouin,integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by positivity)]
  have hi := integrable_inv_one_add_mul_sq (inv_ne_zero hr.ne')
  have hh := setIntegral_le_integral (s := Ioc (-π) π) hi (ae_of_all _ fun k => by positivity)
  rw [integral_univ_inv_one_add_mul_sq,abs_of_pos (inv_pos.mpr hr)] at hh
  calc _ ≤ (2*π)⁻¹*(π/r⁻¹) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by field_simp

theorem wave_low_bound (hd : 2 ≤ d) :
    ∃ U B : ℝ, 0 ≤ U ∧ 0 ≤ B ∧ ∀ (q : Matrix (Fin d) (Fin d) ℂ) (hH : qᴴ=q) (h0 : q ≠ 0) (hq : trace q=0)
      (τ r : ℝ), 1 ≤ τ → 0 ≤ r → (bondWeight hH h0 hq (exp τ)).real (Prod.fst ⁻¹' {k : ℝ | |k| ≤ r}) ≤
      U*r*exp ((4/3)*τ+B*Phi τ) := by
  obtain ⟨c,-,hX⟩ := exists_concrete_chain hd
  obtain ⟨C,hC,H⟩ := departure_upper c
  refine ⟨2*C/π,C,by positivity,hC,?_⟩
  intro q hH h0 hq τ r hτ hr
  obtain ⟨X,hI,-,-⟩ := hX q hH h0 hq
  rw [bondWeight_wave hH h0 hq (measurableSet_le continuous_abs.measurable measurable_const)]
  let s := {k : ℝ | |k| ≤ r}
  have hi : Integrable (fun k => ∫ ω, kernT (exp τ) ω ∂Ik q k) brillouin := by
    have hh := (joint_kernel_integrable hH h0 hq (exp τ)).integral_compProd
    exact hh
  have h : ∀ᵐ k ∂brillouin, (∫ ω, kernT (exp τ) ω ∂Ik q k) ≤ 2*C*exp ((4/3)*τ+C*Phi τ) := by
    filter_upwards [ae_brillouin_Dk] with k hk
    have hh := H (Kf d) X k τ hτ
    rw [← one_sub_Ckt_eq, X.one_sub_Ckt_eq_kern,hI] at hh
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
    linarith
  calc _ ≤ ∫ _ in s, 2*C*exp ((4/3)*τ+C*Phi τ) ∂brillouin := integral_mono_ae hi.integrableOn (integrable_const _)
          (ae_restrict_of_ae h)
    _ ≤ _ := by
      rw [setIntegral_const,smul_eq_mul]
      have hh := mul_le_mul_of_nonneg_right (brillouin_low r hr) (show 0 ≤ 2*C*exp ((4/3)*τ+C*Phi τ) by positivity)
      convert hh using 1 <;> ring

theorem wave_high_bound (hd : 2 ≤ d) (hH : qᴴ=q) (h0 : q ≠ 0) (hq : trace q=0) (t : ℝ)
    {r : ℝ} (hr : 0 < r) : (bondWeight hH h0 hq t).real (Prod.fst ⁻¹' {k : ℝ | r ≤ |k|}) ≤ π^2/r := by
  obtain ⟨c,-,hX⟩ := exists_concrete_chain hd
  obtain ⟨X,hI,-,-⟩ := hX q hH h0 hq
  let s := {k : ℝ | r ≤ |k|}
  have hms : MeasurableSet s := measurableSet_le measurable_const continuous_abs.measurable
  let g := fun k : ℝ => (1+(r⁻¹*k)^2)⁻¹
  have hg k : 0 ≤ g k := by dsimp [g]; positivity
  have hgi : Integrable g brillouin := by
    apply (integrable_const (1:ℝ)).mono' (by dsimp [g]; fun_prop)
    exact ae_of_all _ fun k => by rw [Real.norm_of_nonneg (hg _)]; dsimp [g]; exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (r⁻¹*k)])
  have hC : 0 ≤ 2*π^2/r^2 := by positivity
  rw [bondWeight_wave hH h0 hq hms]
  have hi : Integrable (fun k => ∫ ω, kernT t ω ∂Ik q k) brillouin := (joint_kernel_integrable hH h0 hq t).integral_compProd
  have hb : ∀ᵐ k ∂brillouin.restrict s, (∫ ω, kernT t ω ∂Ik q k) ≤ (2*π^2/r^2)*g k := by
    filter_upwards [ae_restrict_of_ae ae_brillouin,ae_restrict_of_ae ae_brillouin_Dk,ae_restrict_mem hms] with k hk hkD hks
    have hj := Dk_ge_abs_jordan hk.2
    have h0' := one_sub_Ckt_le_two X k t
    rw [X.one_sub_Ckt_eq_kern,hI] at h0'
    have hs' : r^2 ≤ k^2 := by simpa using pow_le_pow_left₀ hr.le (show r ≤ |k| from hks) 2
    have hj' := pow_le_pow_left₀ (show 0 ≤ 2/π*|k| by positivity) hj 2
    rw [mul_pow, sq_abs] at hj'
    have hf : (∫ ω, kernT t ω ∂Ik q k) ≤ 4/(Dk k)^2 := by rw [le_div_iff₀ (sq_pos_of_pos hkD)]; linarith
    refine hf.trans ?_
    dsimp [g]
    have hden : 0 < 1+(r⁻¹*k)^2 := by positivity
    rw [← div_eq_mul_inv,div_le_div_iff₀ (sq_pos_of_pos hkD) hden]
    have hj'' : 4*k^2 ≤ π^2 * (Dk k)^2 := by
      field_simp at hj'
      nlinarith [pi_pos]
    field_simp
    nlinarith
  calc _ ≤ ∫ k in s, (2*π^2/r^2)*g k ∂brillouin := integral_mono_ae hi.integrableOn (hgi.const_mul _).integrableOn hb
    _ ≤ ∫ k, (2*π^2/r^2)*g k ∂brillouin := setIntegral_le_integral (hgi.const_mul _)
          (ae_of_all _ fun k => mul_nonneg hC (hg k))
    _ ≤ _ := by
      rw [integral_const_mul]
      have hh := mul_le_mul_of_nonneg_left (brillouin_cauchy hr) hC
      change _ * (∫ k, g k ∂brillouin) ≤ _ at hh
      refine hh.trans_eq ?_
      field_simp
end Kpz.Transport
