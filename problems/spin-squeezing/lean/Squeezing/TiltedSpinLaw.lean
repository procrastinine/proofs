module

public import Squeezing.TiltedSpinNoise

@[expose] public section

/-!
# Optimal readout cost before the first collapse

For any diverging time small compared with the square root of the
volume, the deterministic detector and the infimum over all actual
readout axes have the same leading cost. Its two terms depend only on
the longitudinal polarization, transverse variance and twist strength.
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

def prediction (N : ℕ) (a m p t : ℝ) :=
  scale N a m p t ^ 2 / ((a*m)^2*m^2*t^2)

theorem prediction_eq (hn : 0 < N) (hm : 0 < m) (hp : 0 < p) (ha : a ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    prediction N a m p t = variance m p / (m^4*a^2*t^2) +
      variance m p ^ 3 * a^4 * t^4 / (6*m^2*N^2) := by
  rw [prediction,scale,width_sq (variance_pos hm hp),curvature,phase,eps_sq]
  field_simp

namespace Regime

variable (g : Regime ρ H m p a B t E)
include g

theorem trial_limit :
    Tendsto (fun i => trial (ρ i) (H i) (t i) (direction (n i) a m p (t i)) /
      prediction (n i) a m p (t i)) atTop (𝓝 1) := by
  have hm := g.m_pos
  have ha := g.twist
  have hh := (g.readout_variance.mul_const ((a*m)^2*m^2)).div
    (g.norm_direction.mul (g.signal_limit.pow 2)) (by positivity)
  rw [one_mul,div_self (by positivity)] at hh
  refine hh.congr' ?_
  filter_upwards [g.time,g.signal_ne] with i hi hs
  have hw := g.scale_pos i
  simp only [Pi.div_apply]
  unfold trial prediction readout
  field_simp

theorem floor_limit :
    Tendsto (fun i => floorCost (ρ i) (H i) (t i) (direction (n i) a m p (t i)) /
      prediction (n i) a m p (t i)) atTop (𝓝 1) := by
  have hm := g.m_pos
  have hv := g.v_pos
  have ha := g.twist
  have hh := (g.determinant.mul_const ((a*m)^2*m^2)).div
    (g.trace_limit.mul (g.signal_limit.pow 2)) (by positivity)
  rw [show variance m p*((a*m)^2*m^2)=(a*m)^2*variance m p*m^2 by ring,
    div_self (by positivity)] at hh
  refine hh.congr' ?_
  filter_upwards [g.time,g.signal_ne,g.trace_pos] with i hi hs ht
  have hw := g.scale_pos i
  simp only [Pi.div_apply]
  unfold floorCost prediction
  field_simp

theorem trial_witness :
    ∀ᶠ i in atTop, Witness (output (ρ i) (H i) (t i))
      (trial (ρ i) (H i) (t i) (direction (n i) a m p (t i))) := by
  filter_upwards [g.volume,g.state,g.dynamics,g.signal_ne] with i hn hd hc hs
  exact hc.trial hn hd.toEquilibrium hs _

theorem prediction_small :
    Tendsto (fun i => prediction (n i) a m p (t i)) atTop (𝓝 0) := by
  have hh := (g.scale_time.pow 2).div_const ((a*m)^2*m^2)
  rw [zero_pow (by decide : 2 ≠ 0),zero_div] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [div_pow,prediction,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]
  ring

theorem law :
    Tendsto (fun i => Mixed.cost (output (ρ i) (H i) (t i)) /
      prediction (n i) a m p (t i)) atTop (𝓝 1) := by
  have hh : ∀ᶠ i in atTop, floorCost (ρ i) (H i) (t i) (direction (n i) a m p (t i)) ≤
      Mixed.cost (output (ρ i) (H i) (t i)) ∧
      Mixed.cost (output (ρ i) (H i) (t i)) ≤ trial (ρ i) (H i) (t i) (direction (n i) a m p (t i)) := by
    filter_upwards [g.volume,g.state,g.dynamics,g.signal_ne,g.trace_pos] with i hn hd hc hs ht
    exact hc.sandwich hn hd.toEquilibrium hs ht
  have hp (i) : 0 ≤ prediction (n i) a m p (t i) := by unfold prediction; positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' g.floor_limit g.trial_limit ?_ ?_
  · exact hh.mono fun i h => div_le_div_of_nonneg_right h.1 (hp i)
  exact hh.mono fun i h => div_le_div_of_nonneg_right h.2 (hp i)

theorem physical :
    Tendsto (fun i => Mixed.cost (output (ρ i) (H i) (t i)) /
      (variance m p / (m^4*a^2*t i^2) +
        variance m p ^ 3 * a^4 * t i^4 / (6*m^2*n i^2))) atTop (𝓝 1) := by
  refine g.law.congr' ?_
  filter_upwards [g.time,g.volume] with i hi hn
  rw [prediction_eq hn g.m_pos g.p_pos g.twist hi]

theorem scalable : Tendsto (fun i => Mixed.cost (output (ρ i) (H i) (t i))) atTop (𝓝 0) := by
  have hh := g.law.mul g.prediction_small
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [g.time] with i hi
  have hw := g.scale_pos i
  have hm := g.m_pos
  have ha := g.twist
  exact div_mul_cancel₀ _ (by unfold prediction; positivity)

end Regime

end Squeezing.TiltedSpin
