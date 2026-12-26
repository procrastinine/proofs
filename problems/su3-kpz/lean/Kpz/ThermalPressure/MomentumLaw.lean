import Kpz.ThermalPressure.JointHat
import Kpz.ThermalTransport.CurrentVariance

/-!
# The spectral law of a charge resolved in momentum

The mean of a momentum hat against the law of a local vector is the integral
of the hat against the momentum density `φ(k,t)`. A lower bound for the
change of the spin spectrum on an interval of momenta therefore gives a lower
bound for the mean of `1 - cos tω` over the corresponding part of the law.
-/

noncomputable section

open Real Filter MeasureTheory Set Kpz.Profile Kpz.Profile.Cut Kpz.Setting
open scoped Topology BigOperators ComplexConjugate InnerProductSpace ENNReal NNReal

namespace Kpz.ThermalPressure.Joint

open ThermalTransport

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} [MeasurableSpace X] [BorelSpace X] {e : H}

lemma conj_fourier_ph (n : ℤ) (k : ℝ) : conj (fourier n (k : AddCircle (2*π))) = ph k n := by
  rw [fourier_coe_apply,ph,← Complex.exp_conj]
  congr 1
  simp only [map_div₀,map_mul,Complex.conj_I,Complex.conj_ofReal,map_intCast,map_ofNat]
  push_cast
  field_simp

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
/-- The Fourier series of the hat about `k₀` on the spectrum. -/
lemma Model.bump_series (A : Model E R ρ) {k₀ h : ℝ} (hh : 0 < h) (hπ : h ≤ π) (x : X) :
    HasSum (fun n : ℤ => (hatCoeff h n : ℂ)*ph k₀ n*A.space n x) ((A.bump k₀ h x : ℝ) : ℂ) := by
  rw [A.bump_hat]
  refine (hat_series hh hπ _).congr_fun ?_
  intro n
  have h₁ : fourier n (A.angle x - (k₀ : AddCircle (2*π))) =
      fourier n (A.angle x)*conj (fourier n (k₀ : AddCircle (2*π))) := by
    rw [fourier_apply,fourier_apply,fourier_apply,smul_sub,sub_eq_add_neg,
      AddCircle.toCircle_add,Circle.coe_mul,← fourier_apply,← fourier_apply]
    rw [← fourier_neg']
  rw [h₁,A.fourier_angle,conj_fourier_ph]; ring

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma Model.time_norm (A : Model E R ρ) (t : ℝ) (x : X) : ‖A.time t x‖ = 1 :=
  unitary_value ρ A.faithful (by rw [A.evolution]; exact time_unitary E t) x

/-- The mean of the hat times the evolution phase, as a series over translations. -/
lemma Model.bump_mean (A : Model E R ρ) {k₀ h : ℝ} (hh : 0 < h) (hπ : h ≤ π) (t : ℝ) :
    ∫ x, ((A.bump k₀ h x : ℝ) : ℂ)*A.time t x ∂cyclicLaw ρ e =
      ∑' n : ℤ, (hatCoeff h n : ℂ)*ph k₀ n*⟪e,E.T n (E.U t e)⟫_ℂ := by
  have hfin : IsFiniteMeasure (cyclicLaw ρ e) := by unfold cyclicLaw; infer_instance
  obtain ⟨F,hF⟩ : ∃ F : ℤ → X → ℂ, F = fun n x =>
      (hatCoeff h n : ℂ)*ph k₀ n*(A.space n x*A.time t x) := ⟨_,rfl⟩
  have hc (n : ℤ) : Continuous (F n) := by
    rw [hF]
    exact continuous_const.mul ((A.space n).continuous.mul (A.time t).continuous)
  have hn (n : ℤ) (x : X) : ‖F n x‖ = hatCoeff h n := by
    rw [hF]
    simp only [norm_mul,Complex.norm_real,norm_ph,A.space_unit,A.time_norm,mul_one]
    exact Real.norm_of_nonneg (hatCoeff_nonneg hh n)
  have hi (n : ℤ) : Integrable (F n) (cyclicLaw ρ e) :=
    (integrable_const (hatCoeff h n)).mono' (hc n).aestronglyMeasurable
      (ae_of_all _ fun x => (hn n x).le)
  have h₁ := integral_tsum_of_summable_integral_norm hi (by
    simp only [hn,integral_const,smul_eq_mul]
    exact (hatCoeff_summable hh).mul_left _)
  have h₂ (n : ℤ) : ∫ x, F n x ∂cyclicLaw ρ e =
      (hatCoeff h n : ℂ)*ph k₀ n*⟪e,E.T n (E.U t e)⟫_ℂ := by
    have h₃ := integral_cyclicLaw ρ e (A.space n*A.time t)
    rw [map_mul,A.shift,A.evolution] at h₃
    rw [hF]
    simp only
    rw [integral_const_mul]
    congr 1
  simp only [h₂] at h₁
  rw [h₁]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  have h₄ := (A.bump_series (k₀ := k₀) hh hπ x).mul_right (A.time t x)
  rw [← h₄.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [hF]
  ring

/-- The integral of the hat against a phase over one period. -/
lemma hat_phase {k₀ h : ℝ} (hh : 0 < h) (hπ : h ≤ π) (n : ℤ) :
    ∫ k in (k₀-π)..(k₀+π), hat h ((k-k₀ : ℝ) : AddCircle (2*π))*ph k n =
      2*π*((hatCoeff h n : ℂ)*ph k₀ n) := by
  have h₁ := hat_coeff hh hπ n
  rw [fourierCoeff_eq_intervalIntegral (hat h) n (-π),show -π + 2*π = π by ring] at h₁
  have h₂ : ∫ k in (k₀-π)..(k₀+π), hat h ((k-k₀ : ℝ) : AddCircle (2*π))*ph k n =
      ∫ y in (-π)..π, hat h ((y : ℝ) : AddCircle (2*π))*ph (y+k₀) n := by
    rw [show k₀-π = -π+k₀ by ring,show k₀+π = π+k₀ by ring,
      ← intervalIntegral.integral_comp_add_right (fun k => hat h ((k-k₀ : ℝ) : AddCircle (2*π))*ph k n)]
    simp only [add_sub_cancel_right]
  have h₃ (y : ℝ) : hat h ((y : ℝ) : AddCircle (2*π))*ph (y+k₀) n =
      ph k₀ n*(fourier (-n) (y : AddCircle (2*π)) • hat h (y : AddCircle (2*π))) := by
    have h₄ : fourier (-n) (y : AddCircle (2*π)) = ph y n := by
      rw [_root_.fourier_neg,conj_fourier_ph]
    have h₅ : ph (y+k₀) n = ph y n*ph k₀ n := by
      unfold ph
      rw [← Complex.exp_add]
      congr 1
      push_cast; ring
    rw [h₄,h₅,smul_eq_mul]; ring
  rw [h₂]
  simp only [h₃]
  rw [intervalIntegral.integral_const_mul]
  have h₆ : (2*π:ℝ) ≠ 0 := by positivity
  rw [Complex.real_smul] at h₁
  have h₇ : ((1/(2*π):ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h₈ : (∫ x in (-π)..π, fourier (-n) (x : AddCircle (2*π)) • hat h (x : AddCircle (2*π))) =
      2*π*(hatCoeff h n : ℂ) := by
    rw [← h₁]
    push_cast
    have : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    field_simp
  rw [h₈]; ring

/-- **The law resolved in momentum.** -/
theorem Model.bump_density (A : Model E R ρ) (he : e ∈ E.core) {k₀ h : ℝ} (hh : 0 < h)
    (hπ : h ≤ π) (t : ℝ) :
    2*π*∫ x, ((A.bump k₀ h x : ℝ) : ℂ)*A.time t x ∂cyclicLaw ρ e =
      ∫ k in (k₀-π)..(k₀+π), hat h ((k-k₀ : ℝ) : AddCircle (2*π))*E.phi e e k t := by
  rw [A.bump_mean hh hπ t,← tsum_mul_left]
  have hs := E.summable_corr he he t
  have hle : k₀-π ≤ k₀+π := by linarith [pi_pos]
  have hcont : Continuous fun k : ℝ => hat h ((k-k₀ : ℝ) : AddCircle (2*π)) :=
    (hat h).continuous.comp (continuous_quotient_mk'.comp (by fun_prop))
  obtain ⟨F,hF⟩ : ∃ F : ℤ → ℝ → ℂ, F = fun n k =>
      hat h ((k-k₀ : ℝ) : AddCircle (2*π))*ph k n*⟪e,E.T n (E.U t e)⟫_ℂ := ⟨_,rfl⟩
  have hF₁ (n : ℤ) : Continuous (F n) := by
    rw [hF]; exact (hcont.mul (continuous_ph n)).mul continuous_const
  have hb (k : ℝ) : ‖hat h ((k-k₀ : ℝ) : AddCircle (2*π))‖ ≤ 1 := by
    change ‖((max 0 (1 - ‖((k-k₀ : ℝ) : AddCircle (2*π))‖/h) : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_of_nonneg (le_max_left _ _)]
    refine max_le zero_le_one ?_
    have : 0 ≤ ‖((k-k₀ : ℝ) : AddCircle (2*π))‖/h := by positivity
    linarith
  have hF₂ (n : ℤ) (k : ℝ) : ‖F n k‖ ≤ ‖⟪e,E.T n (E.U t e)⟫_ℂ‖ := by
    rw [hF]
    simp only [norm_mul,norm_ph,mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb k)
  have h₁ := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := k₀-π) (b := k₀+π) (F := F)
    (f := fun k => hat h ((k-k₀ : ℝ) : AddCircle (2*π))*E.phi e e k t)
    (fun n _ => ‖⟪e,E.T n (E.U t e)⟫_ℂ‖)
    (fun n => (hF₁ n).aestronglyMeasurable) (fun n => ae_of_all _ fun k _ => hF₂ n k)
    (ae_of_all _ fun k _ => hs) (intervalIntegrable_const) (ae_of_all _ fun k _ => by
      rw [hF]
      have h₂ : HasSum (fun n : ℤ => hat h ((k-k₀ : ℝ) : AddCircle (2*π))*
          (ph k n*⟪e,E.T n (E.U t e)⟫_ℂ))
          (hat h ((k-k₀ : ℝ) : AddCircle (2*π))*E.phi e e k t) :=
        (E.summable_phi he he k t).hasSum.mul_left _
      simp only [mul_assoc]
      exact h₂)
  rw [← h₁.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [hF]
  simp only
  rw [intervalIntegral.integral_mul_const,hat_phase hh hπ n]
  ring

/-- **The mean of a hat with an evolution phase** is the mean of a hat on the line of momenta. -/
theorem Model.hat_mean (A : Model E R ρ) (he : e ∈ E.core) {k₀ h : ℝ} (hh : 0 < h)
    (hπ : h ≤ π) : ∃ g : ℝ → ℝ, Continuous g ∧ (∀ k, 0 ≤ g k) ∧
      (∫ k in (k₀-π)..(k₀+π), g k) = h ∧
      (∀ k ∈ Icc (k₀-π) (k₀+π), h ≤ |k-k₀| → g k = 0) ∧
      ∀ t, 2*π*∫ x, ((A.bump k₀ h x : ℝ):ℂ)*A.time t x ∂cyclicLaw ρ e =
          ∫ k in (k₀-π)..(k₀+π), (g k:ℂ)*E.phi e e k t := by
  have hcont : Continuous fun k : ℝ => hat h ((k-k₀ : ℝ) : AddCircle (2*π)) :=
    (hat h).continuous.comp (continuous_quotient_mk'.comp (by fun_prop))
  obtain ⟨g,hg⟩ : ∃ g : ℝ → ℝ, g = fun k => (hat h ((k-k₀ : ℝ) : AddCircle (2*π))).re := ⟨_,rfl⟩
  have hgc : Continuous g := by rw [hg]; exact Complex.continuous_re.comp hcont
  have hgh (k : ℝ) : hat h ((k-k₀ : ℝ) : AddCircle (2*π)) = (g k : ℂ) := by rw [hg]; rfl
  have hg₀ (k : ℝ) : 0 ≤ g k := by rw [hg]; exact le_max_left _ _
  have harea : ∫ k in (k₀-π)..(k₀+π), g k = h := by
    have h₁ := hat_phase (k₀ := k₀) hh hπ 0
    have h₂ : (hatCoeff h 0) = h/(2*π) := by rw [hatCoeff,ite_eq_left rfl]
    simp only [show ∀ k, ph k 0 = 1 from fun k => by simp [ph],mul_one,hgh,h₂] at h₁
    rw [intervalIntegral.integral_ofReal] at h₁
    have h₃ : (2*π*((h/(2*π):ℝ):ℂ) : ℂ) = ((h:ℝ):ℂ) := by
      push_cast
      have : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
      field_simp
    rw [h₃] at h₁
    exact_mod_cast h₁
  have hsupp (k : ℝ) (hk : k ∈ Icc (k₀-π) (k₀+π)) (hk₁ : h ≤ |k-k₀|) : g k = 0 := by
    have h₂ : |k-k₀| ≤ π := abs_le.mpr ⟨by linarith [hk.1],by linarith [hk.2]⟩
    have h₃ := (hgh k).symm.trans (hat_coe h₂)
    rw [Complex.ofReal_inj] at h₃
    rw [h₃]
    refine max_eq_left ?_
    rwa [sub_nonpos,le_div_iff₀ hh,one_mul]
  refine ⟨g,hgc,hg₀,harea,hsupp,fun t => ?_⟩
  rw [A.bump_density he (k₀ := k₀) hh hπ t]
  simp only [hgh]

/-- **The mean of the change of the density near a momentum.** The mean of a hat under the
spectral law is the mean of a hat on the line of momenta. -/
theorem Model.hat_change (A : Model E R ρ) (he : e ∈ E.core) {k₀ h : ℝ} (hh : 0 < h)
    (hπ : h ≤ π) : ∃ g : ℝ → ℝ, Continuous g ∧ (∀ k, 0 ≤ g k) ∧
      (∫ k in (k₀-π)..(k₀+π), g k) = h ∧
      (∀ k ∈ Icc (k₀-π) (k₀+π), h ≤ |k-k₀| → g k = 0) ∧
      ∀ t, Integrable (fun x => (A.bump k₀ h x : ℝ)*(1 - (A.time t x).re)) (cyclicLaw ρ e) ∧
        2*π*∫ x, (A.bump k₀ h x : ℝ)*(1 - (A.time t x).re) ∂cyclicLaw ρ e =
          ∫ k in (k₀-π)..(k₀+π), g k*((E.phi e e k 0).re - (E.phi e e k t).re) := by
  have hfin : IsFiniteMeasure (cyclicLaw ρ e) := by unfold cyclicLaw; infer_instance
  obtain ⟨g,hgc,hg₀,harea,hsupp,hmean⟩ := A.hat_mean he (k₀ := k₀) hh hπ
  have hbc (s : ℝ) : Integrable (fun x => ((A.bump k₀ h x : ℝ) : ℂ)*A.time s x) (cyclicLaw ρ e) := by
    refine (integrable_const (1:ℝ)).mono' ((Complex.measurable_ofReal.comp
      (measurable_subtype_coe.comp (A.bump_measurable k₀ h))).mul
        (A.time s).continuous.measurable).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul,A.time_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast A.bump_le_one hh x
  have hbi (s : ℝ) : Integrable (fun x => (A.bump k₀ h x : ℝ)*(A.time s x).re) (cyclicLaw ρ e) :=
    (hbc s).re.congr (ae_of_all _ fun x => Complex.re_ofReal_mul _ _)
  have hp (s : ℝ) : 2*π*∫ x, (A.bump k₀ h x : ℝ)*(A.time s x).re ∂cyclicLaw ρ e =
      ∫ k in (k₀-π)..(k₀+π), g k*(E.phi e e k s).re := by
    have h₁ := congrArg Complex.re (hmean s)
    have h₂ : (∫ x, ((A.bump k₀ h x : ℝ) : ℂ)*A.time s x ∂cyclicLaw ρ e).re =
        ∫ x, (A.bump k₀ h x : ℝ)*(A.time s x).re ∂cyclicLaw ρ e :=
      (integral_re (hbc s)).symm.trans
        (integral_congr_ae (ae_of_all _ fun x => Complex.re_ofReal_mul _ _))
    rw [show (2*π:ℂ) = ((2*π:ℝ):ℂ) by push_cast; ring,Complex.re_ofReal_mul,h₂] at h₁
    have h₄ := intervalIntegral.intervalIntegral_re (((Complex.continuous_ofReal.comp hgc).mul
      (E.continuous_phi he he s)).intervalIntegrable (μ := volume) (k₀-π) (k₀+π))
    exact h₁.trans (h₄.symm.trans
      (intervalIntegral.integral_congr fun k _ => Complex.re_ofReal_mul _ _))
  have h₀ : A.time 0 = 1 := A.faithful (by rw [A.evolution,E.group.zero,map_one])
  have hci (s : ℝ) : IntervalIntegrable (fun k => g k*(E.phi e e k s).re) volume (k₀-π) (k₀+π) :=
    (hgc.mul (Complex.continuous_re.comp (E.continuous_phi he he s))).intervalIntegrable _ _
  have hz : Integrable (fun x => (A.bump k₀ h x : ℝ)*((1 : C(X,ℂ)) x).re) (cyclicLaw ρ e) := by
    rw [← h₀]; exact hbi 0
  refine ⟨g,hgc,hg₀,harea,hsupp,fun t => ⟨(hz.sub (hbi t)).congr (ae_of_all _ fun x => ?_),?_⟩⟩
  · simp only [Pi.sub_apply,ContinuousMap.one_apply,Complex.one_re]
    ring
  · simp only [mul_sub]
    rw [intervalIntegral.integral_sub (hci 0) (hci t),← hp,← hp,← mul_sub,h₀,
      ← integral_sub hz (hbi t)]
    simp only [ContinuousMap.one_apply,Complex.one_re]

/-- A lower bound for the change of the momentum density on an interval gives a lower bound for the
mean of `1 - cos tω` on the corresponding part of the law. -/
theorem Model.interval_mean (A : Model E R ρ) (he : e ∈ E.core) {k₀ h : ℝ} (hh : 0 < h)
    (hπ : h ≤ π) {t b : ℝ}
    (hb : ∀ k, |k-k₀| ≤ h → b ≤ (E.phi e e k 0).re - (E.phi e e k t).re) :
    b*h ≤ 2*π*∫ x in A.interval k₀ (2*h), (1 - (A.time t x).re) ∂cyclicLaw ρ e := by
  have hfin : IsFiniteMeasure (cyclicLaw ρ e) := by unfold cyclicLaw; infer_instance
  have hle : k₀-π ≤ k₀+π := by linarith [pi_pos]
  obtain ⟨g,hgc,hg₀,harea,hsupp,hmean⟩ := A.hat_change he (k₀ := k₀) hh hπ
  obtain ⟨hint,hmean⟩ := hmean t
  have hpt (k : ℝ) (hk : k ∈ Icc (k₀-π) (k₀+π)) :
      b*g k ≤ g k*((E.phi e e k 0).re - (E.phi e e k t).re) := by
    rcases le_total h |k-k₀| with hk₁ | hk₁
    · rw [hsupp k hk hk₁]; simp
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hb k hk₁) (hg₀ k)
  have h₅ := intervalIntegral.integral_mono_on hle
    ((hgc.intervalIntegrable (μ := volume) _ _).const_mul b) ((hgc.mul ((Complex.continuous_re.comp
      (E.continuous_phi he he 0)).sub (Complex.continuous_re.comp
        (E.continuous_phi he he t)))).intervalIntegrable (μ := volume) _ _) hpt
  rw [intervalIntegral.integral_const_mul,harea] at h₅
  refine (h₅.trans (le_of_eq hmean.symm)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← integral_indicator (A.interval_measurable _ _)]
  have h₁ (x : X) : 0 ≤ 1 - (A.time t x).re := by
    have := (Complex.re_le_norm _).trans (A.time_norm t x).le
    linarith
  refine integral_mono hint (((integrable_const (1:ℝ)).sub
    ((integrable_const (1:ℝ)).mono' (Complex.measurable_re.comp
      (A.time t).continuous.measurable).aestronglyMeasurable (ae_of_all _ fun x =>
        (Complex.abs_re_le_norm _).trans (A.time_norm t x).le))).indicator
          (A.interval_measurable _ _)) fun x => ?_
  by_cases hx : x ∈ A.interval k₀ (2*h)
  · rw [indicator_of_mem hx]
    have h₂ : ((A.bump k₀ h x : NNReal) : ℝ) ≤ 1 := by exact_mod_cast A.bump_le_one hh x
    nlinarith [h₁ x]
  · rw [indicator_of_notMem hx]
    have h₂ : A.bump k₀ h x = 0 := by
      by_contra h₃
      have h₄ := A.bump_support hh h₃
      apply hx
      change ‖_‖ ≤ 2*h/2
      linarith
    rw [h₂]; simp

end Kpz.ThermalPressure.Joint
