module

public import Squeezing.TiltedSpinFamily

@[expose] public section

/-!
# Asymptotic optimality of the clock

The optimal time is rigid along every sequence on which the leading
cost law holds. At this time the explicit transverse axis attains the
same leading coefficient as optimization over all witnesses.
-/

noncomputable section
namespace Squeezing.TiltedSpin

open ChainOperators Conjecture GuardHilbert HybridCasimir HybridGibbs
open Mixed MixedNoise GraphEnergy.Thermal ProductEnergy ProductEnergy.Collective
open GibbsSymmetry TowerIdentity
open Velocity hiding rms
open GraphCost hiding initial
open Finset
open Complex (I)
open scoped InnerProductSpace

variable {N k l : ℕ} {K T U V σ : Op N} {β J m A a p : ℝ}

open Filter
open scoped Topology

variable {n : ℕ → ℕ} {ρ H : ∀ i, Op (n i)} {B : ℕ → ℝ}
  {t r c w E : ℕ → ℝ} {v : ℝ}

namespace Regime

variable (g : Regime ρ H m p a B t E)
include g

theorem prediction_pos :
    ∀ᶠ i in atTop, 0 < prediction (n i) a m p (t i) := by
  filter_upwards [g.time] with i hi
  have hw := g.scale_pos i
  have hm := g.m_pos
  have ha := g.twist
  unfold prediction
  positivity

theorem cubic {x : ℝ} (hx : 0 < x)
    (ht : Tendsto (fun i => t i/step (n i)) atTop (𝓝 x)) :
    Tendsto (fun i => step (n i)^2 * Mixed.cost (output (ρ i) (H i) (t i))) atTop
      (𝓝 (coefficient (polar m p) (speed a m p * x))) ∧
    Tendsto (fun i => step (n i)^2 *
      trial (ρ i) (H i) (t i) (direction (n i) a m p (t i))) atTop
      (𝓝 (coefficient (polar m p) (speed a m p * x))) := by
  have hu := ht.const_mul (speed a m p)
  have hp := polar_pos g.m_pos g.p_pos
  have hv := speed_pos g.m_pos g.p_pos g.twist
  have hs : Tendsto (fun i =>
      coefficient (polar m p) (speed a m p * (t i/step (n i)))) atTop
        (𝓝 (coefficient (polar m p) (speed a m p * x))) :=
    ((tendsto_const_nhds (x:=(1:ℝ))).div
      ((hu.pow 2).const_mul (polar m p^4)) (by positivity)).add
      ((hu.pow 4).div_const (6*polar m p^2))
  have h₁ := hs.mul g.law
  have h₂ := hs.mul g.trial_limit
  rw [mul_one] at h₁ h₂
  constructor
  · refine h₁.congr' ?_
    filter_upwards [g.time,g.volume,g.prediction_pos] with i hi hn hpred
    rw [←rescaled hn g.m_pos g.p_pos g.twist hi,mul_assoc,mul_div_cancel₀ _ hpred.ne']
  refine h₂.congr' ?_
  filter_upwards [g.time,g.volume,g.prediction_pos] with i hi hn hpred
  rw [←rescaled hn g.m_pos g.p_pos g.twist hi,mul_assoc,mul_div_cancel₀ _ hpred.ne']

theorem stability {q : ℝ} (hq : 0 ≤ q) (hu : q < 1) :
    ∀ᶠ i in atTop, q * ProductCost.barrier (polar m p) (speed a m p * (t i/step (n i))) ≤
      step (n i)^2 * Mixed.cost (output (ρ i) (H i) (t i)) := by
  filter_upwards [g.time,g.volume,g.prediction_pos,g.law.eventually_const_lt hu]
    with i hi hn hpred hcost
  have hs := step_pos hn
  have hv := speed_pos g.m_pos g.p_pos g.twist
  refine le_trans (mul_le_mul_of_nonneg_left (ProductCost.gap
    (polar_pos g.m_pos g.p_pos) (by positivity)) hq) ?_
  rw [←rescaled hn g.m_pos g.p_pos g.twist hi,mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hpred).mp hcost.le) (sq_nonneg _)

theorem location
    (hc : Tendsto (fun i => step (n i)^2 * Mixed.cost (output (ρ i) (H i) (t i)))
      atTop (𝓝 (optimum m p))) :
    Tendsto (fun i => t i/step (n i)) atTop (𝓝 (clock a m p)) := by
  have hp := polar_pos g.m_pos g.p_pos
  have hv := speed_pos g.m_pos g.p_pos g.twist
  have hh := hc.div g.law one_ne_zero
  rw [div_one] at hh
  have hb : Tendsto (fun i => ProductCost.barrier (polar m p) (speed a m p * (t i/step (n i))))
      atTop (𝓝 (optimum m p)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · exact Eventually.of_forall fun _ => ProductCost.barrier_min hp _
    filter_upwards [g.time,g.volume,g.law.eventually_ne one_ne_zero] with i hi hn hc'
    have hs := step_pos hn
    have hh' := div_ne_zero_iff.mp hc'
    simp only [Pi.div_apply]
    refine (ProductCost.gap hp (by positivity)).trans_eq ?_
    rw [←rescaled hn g.m_pos g.p_pos g.twist hi]
    field_simp [hh'.1]
  have hs := ((hb.sub_const (optimum m p)).div_const (ProductCost.curvature (polar m p))).sqrt
  rw [sub_self,zero_div,Real.sqrt_zero] at hs
  have hh' : Tendsto (fun i => speed a m p * (t i/step (n i))) atTop
      (𝓝 (Optimal.angle (polar m p))) := by
    apply PairNoise.close_limit tendsto_const_nhds hs
    filter_upwards [g.time,g.volume] with i hi hn
    have hz := step_pos hn
    rw [ProductCost.barrier,optimum,add_sub_cancel_left,
      mul_div_cancel_left₀ _ (ProductCost.curvature_pos hp).ne',
      Real.sqrt_sq_eq_abs,abs_of_pos (show 0 < speed a m p * (t i/step (n i)) by positivity)]
  simpa only [mul_div_cancel_left₀ _ hv.ne',clock] using hh'.div_const (speed a m p)

end Regime

namespace Family

variable {R : ℕ → ℝ} (g : Family ρ H m p a B R)
include g

theorem optimal :
    Tendsto (fun i => step (n i)^2 * Mixed.cost
      (output (ρ i) (H i) (clock a m p * step (n i)))) atTop (𝓝 (optimum m p)) ∧
    Tendsto (fun i => step (n i)^2 * trial (ρ i) (H i) (clock a m p * step (n i))
      (direction (n i) a m p (clock a m p * step (n i)))) atTop (𝓝 (optimum m p)) := by
  have hh := g.at_clock.cubic (clock_pos g.m_pos g.p_pos g.twist) (cubic_fixed g.size _)
  have hv := speed_pos g.m_pos g.p_pos g.twist
  rw [show speed a m p * clock a m p = Optimal.angle (polar m p) from
    mul_div_cancel₀ _ hv.ne'] at hh
  exact hh

theorem readout {q : ℝ} (hq : optimum m p < q) :
    ∀ᶠ i in atTop, Witness (output (ρ i) (H i) (clock a m p * step (n i)))
      (q / (n i:ℝ)^(2/3:ℝ)) := by
  filter_upwards [g.at_clock.trial_witness,g.optimal.2.eventually_lt_const hq,g.volume]
    with i hi hc hn
  rw [←step_sq]
  exact hi.mono ((le_div_iff₀' (sq_pos_of_pos (step_pos hn))).mpr hc.le)

end Family

end Squeezing.TiltedSpin
