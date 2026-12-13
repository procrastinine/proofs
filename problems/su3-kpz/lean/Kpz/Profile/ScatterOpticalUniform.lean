import Kpz.Profile.ScatterMomentUniform
import Kpz.Profile.ScatterOpticalAmplitude
import Kpz.Profile.ScatterOpticalOptimizer
import Kpz.Profile.ScatterOpticalNumerical
import Kpz.Profile.WaveFrequencyStrict

/-!
# Dimension-independent amplitude bounds for the permutation chain

The normalized charge profile, the optical coefficient and the first
absolute frequency moment all admit lower bounds independent of the
number of colours. The finite-height inequalities hold for any
rectangular row. One can choose the same height to optimize all three
estimates.
-/

noncomputable section
open Matrix Real MeasureTheory Set Filter Topology

namespace Kpz.Profile
open Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum Optical

variable {d a : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}
  {μ : ProbabilityMeasure ℝ}

theorem StrongLimit.trial_amplitudes (h : StrongLimit q G)
    (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (ha₁ : 1 ≤ a) (ha : a ≤ d) (r A : ℝ) :
    trialGain (varianceRatio d a) r A ≤ normalizer * G 0 ∧
    trialGain (varianceRatio d a) r A ≤ smoothNormalizer * coefficient G := by
  have hA : ∀ r A : ℝ, 0 < A →
      trialGain (varianceRatio d a) r A ≤ normalizer * G 0 := by
    intro r A hA
    rw [mul_comm,←div_le_iff₀ normalizer_pos]
    exact h.zero_rectangle hd hH h0 ht ha₁ ha r hA
  have hb : trialGain (varianceRatio d a) r A ≤ normalizer * G 0 := by
    rcases lt_trichotomy 0 A with hp | hp | hp
    · exact hA r A hp
    · subst A
      simpa [trialGain] using mul_nonneg normalizer_pos.le (h.nonneg 0)
    · rw [show trialGain (varianceRatio d a) r A = trialGain (varianceRatio d a) (-r) (-A)
        by unfold trialGain; ring]
      exact hA (-r) (-A) (neg_pos.mpr hp)
  refine ⟨hb,hb.trans_eq ?_⟩
  have hn := momentNormalizer_pos (by norm_num : (0:ℝ) < 4/3) (by norm_num)
  rw [coefficient,smoothNormalizer_eq]
  field_simp

theorem StrongLimit.optimal_amplitudes (h : StrongLimit q G)
    (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    let c := varianceRatio d (d/2)
    4383/10000 ≤ optimalGain c ∧
      optimalGain c ≤ normalizer * G 0 ∧ optimalGain c ≤ smoothNormalizer * coefficient G :=
  ⟨optimalGain_uniform (varianceRatio_half hd) (varianceRatio_upper hd _),
    h.trial_amplitudes hd hH h0 ht (by omega : 1 ≤ d/2) (by omega) _ _⟩

theorem StrongLimit.uniform_amplitudes (h : StrongLimit q G)
    (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    1/5 < G 0 ∧ 3/50 < coefficient G := by
  obtain ⟨h₀,h₁,h₂⟩ := h.optimal_amplitudes hd hH h0 ht
  constructor
  · apply lt_of_mul_lt_mul_left _ normalizer_pos.le
    linarith only [h₀,h₁,normalizer_le]
  · apply lt_of_mul_lt_mul_left _ smoothNormalizer_pos.le
    linarith only [h₀,h₂,smoothNormalizer_le]

/-- All three amplitudes obey simultaneous rectangular inequalities.
The same optimal height works for the single-row and two-row tests.
The three-phase frequency estimates hold without any condition on
the mass at zero frequency. -/
def UniformAmplitudes (d : ℕ) (G : ℝ → ℝ) (μ : ProbabilityMeasure ℝ) : Prop :=
      18/65 ≤ G 0 ∧ 7/75 ≤ coefficient G ∧ 13/20 < freqMoment μ 1 ∧
      (∀ β : ℝ, 1+(3/5)*|β|^(4/3:ℝ)/(1+|β|^(4/3:ℝ)/4) ≤
        ∫ x, Real.sqrt (1+β^2*x^2) ∂μ) ∧
      (∀ p : ℝ, 1 < p → p < 4/3 →
        squareLower p ≤ freqMoment μ p*rootNormalizer p ∧
        freqMoment μ p*rootNormalizer p ≤ freqMoment μ p*rootUpper p) ∧
      (∀ a : ℕ, 1 ≤ a → a ≤ d → ∀ r A : ℝ,
        trialGain (varianceRatio d a) r A ≤ normalizer * G 0 ∧
        trialGain (varianceRatio d a) r A ≤ smoothNormalizer * coefficient G) ∧
      (∀ a : ℕ, 1 ≤ a → a ≤ d → ∀ α : ℝ, 0 < α → ∀ r β : ℝ,
        let V := r^2 + 1/4
        let c := varianceRatio d a
        ‖((1+2*β*r*α*c/V:ℝ):ℂ) + Complex.I*((α^2*(V-c):ℝ):ℂ)‖ /
          Real.sqrt (1+α^4*V^2) ≤ ∫ x, Real.sqrt (1+β^2*x^2) ∂μ) ∧
      (∀ a : ℕ, 1 ≤ a → a < d → ∀ r A : ℝ,
        mixedGain (varianceRatio d a) r A ≤ normalizer * G 0 ∧
        mixedGain (varianceRatio d a) r A ≤ smoothNormalizer * coefficient G) ∧
      (∀ a : ℕ, 1 ≤ a → a < d → 2491/1000*varianceRatio d a < freqMoment μ 1) ∧
      (∀ a : ℕ, 1 ≤ a → a < d → ∀ c b L : ℝ, 0 < c → c ≤ varianceRatio d a →
        0 < b → 0 ≤ L → L ≤ b/(b+c) → 3*L^2 ≤ 2 →
        (32*b*c^2)^2 / ((1+b)^6*(1-L^2)) ≤ (freqMoment μ 1)^4) ∧
      (let c := varianceRatio d (d/2)
       optimalGain c ≤ normalizer * G 0 ∧ optimalGain c ≤ smoothNormalizer * coefficient G ∧
       3/5 ≤ peakGain c ∧
       peakGain c ≤ normalizer * G 0 ∧ peakGain c ≤ smoothNormalizer * coefficient G)

theorem StrongLimit.rectangular_amplitudes (h : StrongLimit q G)
    (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) (hμ : FrequencyLaw G μ) :
    UniformAmplitudes d G μ := by
  obtain ⟨hG,_⟩ := h.mixed_uniform hd hH h0 ht
  obtain ⟨_,ho,hj⟩ := h.optimal_amplitudes hd hH h0 ht
  exact ⟨hG,h.mixed_optical_lower hd hH h0 ht,h.frequency_mixed_uniform hd hH h0 ht hμ,
    h.frequency_square_root hd hH h0 ht hμ,fun _ => h.frequency_power_lower hd hH h0 ht hμ,
    fun _ => h.trial_amplitudes hd hH h0 ht,
    fun _ ha₁ ha _ => h.frequency_constraint_rectangle hd hH h0 ht hμ ha₁ ha,
    fun _ => h.mixed_amplitudes hd hH h0 ht,
    fun _ => h.frequency_mixed_rectangle hd hH h0 ht hμ,
    fun _ ha₁ ha _ _ _ => h.frequency_phase_optimal hd hH h0 ht hμ ha₁ ha,
    ho,hj,h.peak_amplitudes hd hH h0 ht⟩

/-- Simultaneous lower bounds for the physical chain. All three
numerical constants apply in every dimension d ≥ 2. -/
theorem exchange_uniform_amplitudes (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0) :
    ∃ (G : ℝ → ℝ) (μ : ProbabilityMeasure ℝ), StrongLimit q G ∧ FrequencyLaw G μ ∧
      UniformAmplitudes d G μ := by
  obtain ⟨G,μ,h,hμ,_⟩ := exchange_frequency hd hH h0 ht
  exact ⟨G,μ,h,hμ,h.rectangular_amplitudes hd hH h0 ht hμ⟩

end Kpz.Profile
