import Kpz.ThermalTransport.Delay

/-!
# Delayed onset along a family of temperatures

There is a quantitative obstruction at every time below a fixed
fraction of the scale. Taking the ratio of inverse temperature to
this scale to zero gives the sharp lower bound for the delay.
The estimate for the canonical response applies at all positive times.
-/

noncomputable section

open Matrix Finset MeasureTheory Filter Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Singlet
open Kpz.ThermalState
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.ThermalTransport.SumRule

variable {ι : Type*} {l : Filter ι} {β a J t : ι → ℝ}
    {X : ι → Spectrum} {f : ι → ℝ → ℝ} {θ c : ℝ}

lemma threshold_power (hc : 0 < c) (hθ : 0 < θ) (he : c < θ^(3/2:ℝ)) :
    c^(2/3:ℝ) < θ := by
  have h := Real.rpow_lt_rpow hc.le he (by norm_num : (0:ℝ) < 2/3)
  rwa [← Real.rpow_mul hθ.le,show (3/2:ℝ)*(2/3)=1 by norm_num,Real.rpow_one] at h

/-- Every fixed fraction below θ to the power three halves is eventually
a lower bound for the delay in units of the scale. -/
theorem delayed (hb : ∀ᶠ i in l, 0 < β i) (ha : ∀ i, 0 < a i) (hj : ∀ i, 0 < J i)
    (h : ∀ i, Bounded (X i) (β i) (J i)) (hf : ∀ i t, f i t = (X i).variance 0 t)
    (hn : ∀ i, (startingTimes (f i) (a i) θ).Nonempty)
    (hl : Tendsto (fun i => β i / scale (β i) (a i) (J i)) l (𝓝 0))
    (hθ : 0 < θ) (hc : 0 < c) (he : c < θ^(3/2:ℝ)) :
    ∀ᶠ i in l, c*scale (β i) (a i) (J i) ≤ delay (f i) (a i) θ := by
  have hu := ((hl.div_const c).const_add 1).const_mul (c^(2/3:ℝ))
  rw [zero_div,add_zero,mul_one] at hu
  filter_upwards [hb,hu.eventually (gt_mem_nhds (threshold_power hc hθ he))] with i hi hu'
  apply (h i).obstruction hi (ha i) (hj i) (hf i) (hn i) hc
  rwa [show β i / (c*scale (β i) (a i) (J i)) = β i / scale (β i) (a i) (J i) / c by ring]

lemma power_vanish (hl : Tendsto (fun i => t i / scale (β i) (a i) (J i)) l (𝓝 0)) :
    Tendsto (fun i => (t i / scale (β i) (a i) (J i))^(2/3:ℝ)) l (𝓝 0) := by
  have h := hl.rpow_const (p := (2/3:ℝ)) (Or.inr (by norm_num))
  rwa [Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)] at h

theorem suppression (hb : ∀ᶠ i in l, 0 < β i) (ha : ∀ i, 0 < a i) (hj : ∀ i, 0 < J i)
    (h : ∀ i, Bounded (X i) (β i) (J i)) (hf : ∀ i u, f i u = (X i).variance 0 u)
    (ht : ∀ᶠ i in l, β i ≤ t i)
    (hl : Tendsto (fun i => t i / scale (β i) (a i) (J i)) l (𝓝 0)) :
    Tendsto (fun i => f i (t i)/(a i*t i^(4/3:ℝ))) l (𝓝 0) := by
  have hu := (power_vanish hl).mul_const 2
  rw [zero_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hb,ht] with i hi hi'
    rw [hf]
    exact div_nonneg ((X i).variance_nonneg _ _) (mul_nonneg (ha i).le
      (Real.rpow_nonneg (hi.le.trans hi') _))
  · filter_upwards [hb,ht] with i hi hi'
    rw [hf]
    refine ((h i).ratio hi (ha i) (hj i) (hi.trans_le hi') 0).trans ?_
    have hp := scale_pos hi (ha i) (hj i)
    have hp' := hi.trans_le hi'
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [min_le_left (β i / t i) ((β i)^2/(3*(t i)^2)),(div_le_one hp').2 hi']

theorem static_suppression (hb : ∀ᶠ i in l, 0 < β i) (ha : ∀ i, 0 < a i) (hj : ∀ i, 0 < J i)
    (h : ∀ i, Bounded (X i) (β i) (J i)) (ht : ∀ᶠ i in l, 0 < t i)
    (hl : Tendsto (fun i => t i / scale (β i) (a i) (J i)) l (𝓝 0)) :
    Tendsto (fun i => switched (X i) (β i) 0 (t i)/(a i*t i^(4/3:ℝ))) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (power_vanish hl) ?_ ?_
  · filter_upwards [ht] with i hi
    exact div_nonneg (switched_nonneg _ _ _ _) (mul_nonneg (ha i).le (Real.rpow_nonneg hi.le _))
  filter_upwards [hb,ht] with i hi hi'
  exact (h i).static_ratio hi (ha i) (hj i) hi' 0

end Kpz.ThermalTransport.SumRule
