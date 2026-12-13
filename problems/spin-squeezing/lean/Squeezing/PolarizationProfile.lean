module

public import Squeezing.PolarizationRegression
public import Squeezing.PolarizationVariance

@[expose] public section

/-!
# Inverse squeezing cost on the whole collapse interval
-/

noncomputable section
namespace Squeezing.Polarization
open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (compactness particles_top)
open Filter
open scoped Topology

variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {p s R : ℕ → ℝ} {K C a : ℝ}

namespace Reading

variable (h : Reading ρ p s R) (hr : Regime n p R)
include h hr
variable (ht : Tendsto (fun k => s k/Real.sqrt (particles (n k))) atTop (𝓝 K))
include ht

theorem trial_profile :
    Tendsto (fun k => (factor (n k) (p k)*trialCost (ρ k))⁻¹ -
      gain (coordinate (n k) (p k) (s k))) atTop (𝓝 0) := by
  have hm := h.contrast (hr.precision h.nonnegative) ht
  obtain ⟨g,hg,he⟩ := h.fitted (hr.precision h.nonnegative) ht
  obtain ⟨d,hd,hz,hv⟩ := h.variance hr ht
  let x := fun k => coordinate (n k) (p k) (s k)
  let y := fun k => (magnetization (ρ k)/p k)^2/(spinDet (ρ k)/weight (x k))
  have hy : Tendsto y atTop (𝓝 ((Real.exp (-K^2/2))^2/d)) := (hm.pow 2).div hv hd.ne'
  have hb := hy.mul (frame_term (x:=x) hr.growth)
  rw [mul_zero] at hb
  have hi := (hy.mul (hg.pow 2)).sub_const 1
  have hdiff : Tendsto (fun k => (y k*g k^2-1)*gain (x k)) atTop (𝓝 0) := by
    by_cases hk : K = 0
    · rw [hz hk,hk] at hi
      norm_num at hi
      apply times_small hi
      exact Eventually.of_forall fun k => by
        rw [abs_of_nonneg (gain_nonneg _)]
        exact gain_bound _
    have hh := (ht.inv₀ hk).mul hr.growth.inv_tendsto_atTop
    rw [mul_zero] at hh
    have hu := hi.mul (far (x:=x) (hh.congr fun k => by simp only [x,coordinate,mul_inv,Pi.inv_apply]))
    rwa [mul_zero] at hu
  have hw := hb.add hdiff
  rw [zero_add] at hw
  apply hw.congr'
  filter_upwards [h.positive,h.centered,h.signal hr ht,he] with k hp hc hs he'
  rw [regression_gain hc hs hp he']
  unfold y x
  ring

theorem profile :
    Tendsto (fun k => (factor (n k) (p k)*cost (ρ k))⁻¹ -
      gain (coordinate (n k) (p k) (s k))) atTop (𝓝 0) := by
  have he := ((h.contrast (hr.precision h.nonnegative) ht).pow 2).mul
    (hr.growth.inv_tendsto_atTop.pow 4)
  rw [zero_pow (by decide : 4 ≠ 0),mul_zero] at he
  apply close_limit (h.trial_profile hr ht) he
  filter_upwards [h.positive,h.centered,h.signal hr ht] with k hp hc hs
  rw [sub_sub_sub_cancel_right]
  exact detector_gain hc hs hp

omit ht in
theorem uniform_signal (hb : ∀ᶠ k in atTop, |s k/Real.sqrt (particles (n k))| ≤ C) :
    ∀ᶠ k in atTop, magnetization (ρ k) ≠ 0 := by
  apply compactness hb
  intro φ hφ K ht'
  exact (h.comp hφ).signal (hr.comp hφ) ht'

omit ht in
theorem uniform_law (hb : ∀ᶠ k in atTop, |s k/Real.sqrt (particles (n k))| ≤ C) :
    Tendsto (fun k => (factor (n k) (p k)*cost (ρ k))⁻¹ -
      gain (coordinate (n k) (p k) (s k))) atTop (𝓝 0) ∧
    Tendsto (fun k => (factor (n k) (p k)*trialCost (ρ k))⁻¹ -
      gain (coordinate (n k) (p k) (s k))) atTop (𝓝 0) := by
  constructor <;> rw [Metric.tendsto_nhds] <;> intro ε hε <;> apply compactness hb <;>
    intro φ hφ K ht'
  · exact Metric.tendsto_nhds.mp ((h.comp hφ).profile (hr.comp hφ) ht') ε hε
  exact Metric.tendsto_nhds.mp ((h.comp hφ).trial_profile (hr.comp hφ) ht') ε hε

end Reading

end Squeezing.Polarization
