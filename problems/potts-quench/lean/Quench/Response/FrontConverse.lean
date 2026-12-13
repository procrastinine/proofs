module

public import Quench.Response.SpacetimeDecay

/-!
# Recovering the propagation front

For a compact spacelike test there is a positive separation from both
fronts. This permits removal of an imaginary-time cutoff by dominated
convergence. The quadratic Fourier bound transfers the result back to
the sampled commutator, for arbitrary smooth spacetime tests.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace Quench

variable {F : (ℝ × ℝ) → ℝ} {γ x A : ℝ} {σ : Measure Lab}

def commutatorReading (σ : Measure Lab) (F : (ℝ × ℝ) → ℝ) :=
  I * ((∫ q, spacetimePacket F q ∂σ) - conj (∫ q, spacetimePacket F q ∂σ))

theorem commutatorReading_eq [IsFiniteMeasure σ] (hc : Continuous F) (hk : HasCompactSupport F) :
    commutatorReading σ F = ∫ z, (F z:ℂ) * labResponse σ z.1 z.2 := by
  let f := fun q z => labWave q z.1 z.2 * (F z:ℂ)
  have h : Continuous (Function.uncurry f) := by unfold f Function.uncurry labWave wave;fun_prop
  have hi : Integrable (Function.uncurry f) (σ.prod volume) := by
    refine ((integrable_const (1:ℝ)).mul_prod (hc.integrable_of_hasCompactSupport hk).norm).mono'
      h.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    simp [f,Function.uncurry,norm_labWave]
  have he : (∫ q, spacetimePacket F q ∂σ) =
      ∫ z, labCorrelation σ z.1 z.2 * (F z:ℂ) := by
    simp only [spacetimePacket_eq hc hk]
    exact (integral_integral_swap hi).trans (by simp only [f, integral_mul_const,labCorrelation])
  let g := fun z => labCorrelation σ z.1 z.2 * (F z:ℂ)
  have hg : Continuous g := labCorrelation_continuous.mul (continuous_ofReal.comp hc)
  have hgk : HasCompactSupport g := (hk.comp_left (g := Complex.ofReal) ofReal_zero).mul_left
  have hj : Integrable g volume := hg.integrable_of_hasCompactSupport hgk
  have ht : Integrable (fun z => conj (g z)) volume :=
    hj.norm.mono' (continuous_conj.comp hg).aestronglyMeasurable (ae_of_all _ fun _ => by simp)
  rw [commutatorReading,he,← integral_conj,← integral_sub hj ht,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  simp only [labResponse_eq,g,map_mul,conj_ofReal]
  ring

theorem spacelike_envelope (hk : HasCompactSupport F)
    (hu : tsupport F ⊆ {z | |z.2| < |z.1-γ*z.2|}) (x : ℝ) :
    ∃ C, ∀ z ∈ tsupport F, envelope x (z.2,z.1-γ*z.2) ≤ C := by
  let f := fun z : ℝ × ℝ => |z.2 - (z.1-γ*z.2)|
  let g := fun z : ℝ × ℝ => |z.2 + (z.1-γ*z.2)|
  have hf : Continuous f := by unfold f;fun_prop
  have hg : Continuous g := by unfold g;fun_prop
  have h₁ (z) (hz : z ∈ tsupport F) : f z ≠ 0 :=
    abs_ne_zero.mpr (sub_ne_zero.mpr (fun he => (hu hz).ne (congrArg abs he)))
  have h₂ (z) (hz : z ∈ tsupport F) : g z ≠ 0 := by
    apply abs_ne_zero.mpr
    intro he
    exact (hu hz).ne ((congrArg abs (eq_neg_of_add_eq_zero_left he)).trans (abs_neg _))
  have he : ContinuousOn (fun z => envelope x (z.2,z.1-γ*z.2)) (tsupport F) :=
    (hf.continuousOn.rpow_const (fun z hz => Or.inl (h₁ z hz))).mul
      (hg.continuousOn.rpow_const (fun z hz => Or.inl (h₂ z hz)))
  obtain ⟨C,hC⟩ := hk.isCompact.exists_bound_of_continuousOn he
  exact ⟨C,fun z hz => (le_abs_self _).trans (hC z hz)⟩

theorem spacelike_power_limit (hx : 0 < x) (hx' : x < 2) (hA : 0 ≤ A)
    (hc : Continuous F) (hk : HasCompactSupport F)
    (hu : tsupport F ⊆ {z | |z.2| < |z.1-γ*z.2|}) :
    Tendsto (fun r => commutatorReading
      (damped (ENNReal.ofReal A • powerSpectrum x) γ r) F) (𝓝[>] 0) (𝓝 0) := by
  let μ := ENNReal.ofReal A • powerSpectrum x
  let u := fun z : ℝ × ℝ => (z.2,z.1-γ*z.2)
  let g := fun r z => (F z:ℂ) * (response μ r (u z).2 (u z).1:ℂ)
  have hμ : Integrable weight μ :=
    (powerSpectrum_integrable hx hx').smul_measure ENNReal.ofReal_ne_top
  obtain ⟨C,hC⟩ := spacelike_envelope hk hu x
  have hn (z) (hz : z ∈ tsupport F) :
      (u z).1 - (u z).2 ≠ 0 ∧ (u z).1 + (u z).2 ≠ 0 := by
    exact ⟨sub_ne_zero.mpr (fun he => (hu hz).ne (congrArg abs he)),fun he =>
      (hu hz).ne ((congrArg abs (eq_neg_of_add_eq_zero_left he)).trans (abs_neg _))⟩
  have ht : Tendsto (fun r => ∫ z, g r z) (𝓝[>] 0) (𝓝 0) := by
    conv => rhs; rw [← integral_zero (α := ℝ × ℝ) (G := ℂ) (μ := volume)]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => ‖F z‖ * (2*A* |C|)) ?_ ?_
      ((hc.integrable_of_hasCompactSupport hk).norm.mul_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ((continuous_ofReal.comp hc).measurable.mul
        (continuous_ofReal.measurable.comp ((response_power_measurable hx hx' hA hr).comp
          (show Measurable u by unfold u; fun_prop)))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r hr
      refine ae_of_all _ fun z => ?_
      by_cases hz : z ∈ tsupport F
      · unfold g
        rw [norm_mul,norm_real,norm_real]
        exact mul_le_mul_of_nonneg_left
          ((response_power_bound (p := u z) hx hx' hA hr (hn z hz).1 (hn z hz).2).trans
          (mul_le_mul_of_nonneg_left ((hC z hz).trans (le_abs_self C)) (by positivity))) (norm_nonneg _)
      · simp [g,image_eq_zero_of_notMem_tsupport hz]
    · refine ae_of_all _ fun z => ?_
      by_cases hz : z ∈ tsupport F
      · have h := response_power hx hx' hA (hn z hz).1 (hn z hz).2
        rw [commutator_outside x (show |(u z).1| ≤ |(u z).2| from (hu hz).le),mul_zero] at h
        simpa only [g,u,μ,ofReal_zero,mul_zero,Function.comp_def] using
          ((continuous_ofReal.tendsto _).comp h).const_mul (F z:ℂ)
      · simp [g,image_eq_zero_of_notMem_tsupport hz]
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have := damped_finite hμ γ hr
  rw [commutatorReading_eq hc hk]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  have he := damped_response hμ hr γ (z.1-γ*z.2) z.2
  rw [sub_add_cancel] at he
  exact congrArg ((F z:ℂ)*·) he.symm

theorem continuum_spacelike (hx : 0 < x) (hx' : x < 2) (hA : 0 ≤ A)
    (hc : Continuous F) (hk : HasCompactSupport F)
    (hu : tsupport F ⊆ {z | |z.2| < |z.1-γ*z.2|})
    (hi : Integrable (spacetimePacket F) (continuum γ x A)) :
    commutatorReading (continuum γ x A) F = 0 := by
  have h := damped_limit (μ := ENNReal.ofReal A • powerSpectrum x) (γ := γ)
    (spacetimePacket_continuous hc hk) hi
  have ht := (h.sub ((continuous_conj.tendsto _).comp h)).const_mul I
  exact tendsto_nhds_unique ht (spacelike_power_limit hx hx' hA hc hk hu)

end Quench
end
