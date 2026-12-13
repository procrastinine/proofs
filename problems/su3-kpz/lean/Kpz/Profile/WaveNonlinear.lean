import Kpz.Profile.WaveVarianceMoment
import Kpz.Profile.WaveFrequencyMaximum
import Kpz.Profile.SharpPhysical

/-!
# The unexplained fraction of the current variance

For the exchange chain in the trace state, prediction by all initial
one-site charges leaves a positive fraction of the transfer variance.
The limit is a statistic of two independent samples of the frequency
law, with an error that decays as a power of time. The moment of the
larger magnitude gives two-sided bounds that improve on the universal
endpoints for every dimension.
-/

noncomputable section

open Real Matrix MeasureTheory Filter Set
open scoped Topology ENNReal

namespace Kpz.Profile

open Kpz.Setting Kpz.Fibre Kpz.Rows Kpz.Transport Kpz.ZeroMomentum
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {G : ℝ → ℝ} {μ ν : ProbabilityMeasure ℝ}

namespace Nonlinear

def maxRatio (μ : ProbabilityMeasure ℝ) : ℝ :=
  maxMoment μ (2/3) / freqMoment μ (2/3)

lemma normalized_bounds (hi : Integrable (fun x => |x|^(2/3:ℝ)) (μ : Measure ℝ))
    (hp : 0 < freqMoment μ (2/3))
    (hs : (μ : Measure ℝ).map (fun x => -x) = μ)
    {b : ℝ} (hb : 0 < b)
    (ht : Tendsto (fun r : ℝ => r^(4/3:ℝ)*Frequency.tail μ r) atTop (𝓝 b)) :
    1 < maxRatio μ ∧ maxRatio μ < 2 ∧
    2^(-4/3:ℝ)*maxRatio μ ≤ fraction μ ∧ fraction μ ≤ maxRatio μ/2 := by
  obtain ⟨R,hR,hl,hu⟩ := split_law hb ht
  obtain ⟨hm,hm'⟩ := maxMoment_strict (by norm_num) hi hR hl hu
  obtain ⟨h₁,h₂⟩ := pair_moment_bounds (by norm_num) (by norm_num) hi hs
  have h₂' : (2:ℝ)^(-4/3:ℝ) = 2^(2/3:ℝ) / 4 := by
    rw [show (-4/3:ℝ) = (2/3:ℝ)-2 by norm_num,Real.rpow_sub (by norm_num)]
    norm_num
  unfold maxRatio fraction
  refine ⟨(one_lt_div hp).mpr hm,(div_lt_iff₀ hp).mpr hm',?_,?_⟩
  · rw [h₂']
    field_simp
    linarith
  field_simp
  linarith

lemma strict_fraction {μ : ProbabilityMeasure ℝ}
    (h : 1 < maxRatio μ ∧ maxRatio μ < 2 ∧
    2^(-4/3:ℝ)*maxRatio μ ≤ fraction μ ∧ fraction μ ≤ maxRatio μ/2) :
    2^(-4/3:ℝ) < fraction μ ∧ fraction μ < 1 := by
  obtain ⟨hl,hu,h₁,h₂⟩ := h
  exact ⟨(lt_mul_of_one_lt_right (by positivity) hl).trans_le h₁,by linarith⟩

end Nonlinear

open Nonlinear

/-- The two-frequency diagnostic is strictly between its universal
endpoints whenever the profile is realized by the exchange chain. -/
theorem StrongLimit.nonlinear_bounds (h : StrongLimit q G) (hd : 2 ≤ d)
    (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    (hμ : FrequencyLaw G μ)
    (hb : 0 < Optical.coefficient G)
    (he : ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ R : ℝ, 1 < R →
      |R^(4/3:ℝ)*Frequency.tail μ R - 3*Optical.coefficient G/2| ≤ C*R^(-η)) :
    1 < maxRatio μ ∧ maxRatio μ < 2 ∧
    2^(-4/3:ℝ)*maxRatio μ ≤ fraction μ ∧ fraction μ ≤ maxRatio μ/2 := by
  obtain ⟨C,η,_,hη,hb'⟩ := he
  have hi := (h.frequency_moment hd hH h0 ht hμ (by norm_num : (0:ℝ) < 2/3)
    (by norm_num)).1
  have hp := h.frequency_moment_pos hd hH h0 ht hμ (by norm_num : (0:ℝ) < 2/3)
    (by norm_num)
  refine normalized_bounds hi hp hμ.symmetric (by positivity : 0 < 3*Optical.coefficient G/2)
    (tendsto_of_power_rate (C := C) hη ?_)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
  exact hb' R hR

namespace Nonlinear

lemma fraction_independent (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0) (ht : trace q = 0)
    {r : Matrix (Fin d) (Fin d) ℂ} (hR : rᴴ = r) (hr : r ≠ 0) (hr' : trace r = 0)
    {t : ℝ} (ht' : 0 < t) :
    ‖Nt q t - projection d (Nt q t)‖^2 / ‖Nt q t‖^2 =
      ‖Nt r t - projection d (Nt r t)‖^2 / ‖Nt r t‖^2 := by
  let N := t^(1/3:ℝ)
  have hn : 0 < N := by unfold N; positivity
  have hw : wave q N = wave r N := by
    funext p
    rw [wave,wave,currentWave,currentWave,
      (Kpz.Main.spectral_charge_independence hd hH h0 ht hR hr hr' _).2]
  have hs : sampled q N = sampled r N := by
    funext p
    simp only [sampled,chargeCos,Kpz.Main.charge_independence hd hH h0 ht hR hr hr']
  have h₁ := residual_fraction hd hH h0 ht hn
  have h₂ := residual_fraction hd hR hr hr' hn
  rw [hw,hs] at h₁
  simpa only [N,scale_cube ht'] using h₁.trans h₂.symm

lemma minimal (v : Hs d) {w : Hs d} (hw : w ∈ space d) :
    ‖v - projection d v‖^2 ≤ ‖v-w‖^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← dist_eq_norm,← dist_eq_norm,projection, Submodule.dist_starProjection_eq_infDist]
  exact Metric.infDist_le_dist_of_mem hw

end Nonlinear

/-- In the fundamental exchange chain the fraction of transfer
variance left by the best linear prediction tends to the same
two-frequency statistic for all colours. The rate and the gap above
the universal lower bound are simultaneous in the colour. The last
inequality applies also to time-dependent linear predictors. -/
theorem exchange_nonlinear (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (ht : trace q = 0) :
    ∃ (G : ℝ → ℝ) (μ : ProbabilityMeasure ℝ),
      StrongLimit q G ∧ FrequencyLaw G μ ∧
      Tendsto (rescaledFrequency hH h0 ht) (𝓝[≠] 0) (𝓝 μ) ∧
      (1 < maxRatio μ ∧ maxRatio μ < 2 ∧
        2^(-4/3:ℝ)*maxRatio μ ≤ fraction μ ∧ fraction μ ≤ maxRatio μ/2) ∧
      2^(-4/3:ℝ) < fraction μ ∧ fraction μ < 1 ∧
      Tendsto (fun t => ‖Nt q t - projection d (Nt q t)‖^2 / ‖Nt q t‖^2)
        atTop (𝓝 (fraction μ)) ∧
      ∃ A η δ : ℝ, 0 < A ∧ 0 < η ∧ 0 < δ ∧ ∀ᶠ t : ℝ in atTop,
        ∀ r : Matrix (Fin d) (Fin d) ℂ, rᴴ = r → r ≠ 0 → trace r = 0 →
        0 < ‖Nt r t‖^2 ∧
        |‖Nt r t - projection d (Nt r t)‖^2 / ‖Nt r t‖^2 - fraction μ| ≤ A*t^(-η) ∧
        ∀ w ∈ space d, (2^(-4/3:ℝ)+δ) * ‖Nt r t‖^2 < ‖Nt r t - w‖^2 := by
  obtain ⟨G,μ,h,hμ,_,hl,hb,he,_⟩ := exchange_frequency hd hH h0 ht
  have hm := h.nonlinear_bounds hd hH h0 ht hμ hb he
  obtain ⟨hs,hu⟩ := strict_fraction hm
  have hh := h.residual_limit hd hH h0 ht hμ
  obtain ⟨A,η,hA,hη,ha⟩ := h.residual_rate hd hH h0 ht hμ
  let δ := (fraction μ - 2^(-4/3:ℝ)) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hs)
  have hj : 2^(-4/3:ℝ) + δ < fraction μ := by unfold δ;linarith
  refine ⟨G,μ,h,hμ,hl,hm,hs,hu,hh,A,η,δ,hA,hη,hδ,?_⟩
  filter_upwards [ha,hh.eventually (lt_mem_nhds hj),eventually_gt_atTop (0:ℝ)]
    with t h₁ h₂ hpos r hR hr hr'
  have hf := fraction_independent hd hH h0 ht hR hr hr' hpos
  change 2^(-4/3:ℝ) + δ < ‖Nt q t - projection d (Nt q t)‖^2 / ‖Nt q t‖^2 at h₂
  rw [hf] at h₁ h₂
  have hp : 0 < ‖Nt r t‖^2 := by
    by_contra! hn
    rw [le_antisymm hn (sq_nonneg _),div_zero] at h₂
    exact (not_lt.mpr (by positivity : 0 ≤ 2^(-4/3:ℝ)+δ)) h₂
  exact ⟨hp,h₁,fun w hw => ((lt_div_iff₀ hp).mp h₂).trans_le (Nonlinear.minimal _ hw)⟩

end Kpz.Profile
