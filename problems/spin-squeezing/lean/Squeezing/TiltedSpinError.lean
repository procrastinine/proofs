module

public import Squeezing.TiltedSpinRegime

@[expose] public section

/-!
# An error negligible compared with the residual noise

The fourth-order remainder may grow at late times. Dividing by the
predicted width leaves one factor of the time divided by the square
root of the volume, which vanishes throughout the observation regime.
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

theorem remainder_limit (B : ℕ → ℝ) (a : ℝ) {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun i => remainder B a (x i)) atTop (𝓝 0) := by
  have hh : Continuous (remainder B a) := by unfold remainder; fun_prop
  have he := (hh.tendsto 0).comp hx
  simpa only [show remainder B a 0 = 0 by simp [remainder],Function.comp_def] using he

namespace Regime

variable (g : Regime ρ H m p a B t E)
include g

theorem envelope_limit :
    Tendsto (fun i => envelope B a (ε (n i)*t i) (phase (n i) (t i)) /
      scale (n i) a m p (t i)) atTop (𝓝 0) := by
  let c := fun i => curvature (n i) a m (t i)
  have hr := width_div_zero g.v_pos c (remainder_limit B a g.early)
  have he := g.early.const_mul ((a/2)^4/6/(m*a^3/6))
  rw [mul_zero] at he
  have hh := (((width_mul_zero g.v_pos c he).abs.mul_const (towerCost B 4 0))).add hr
  rw [abs_zero,zero_mul,zero_add] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [TiltedSpin.envelope,add_div,scale]
  congr 1
  have hp := g.m_pos
  have ha := g.twist
  have hw := width_pos g.v_pos (c i)
  rw [show (a/2)^4/6/(m*a^3/6)*(ε (n i)*t i)*(c i/width (variance m p) (c i)) =
      ((a/2)^4*(ε (n i)*t i)*phase (n i) (t i)/6)/width (variance m p) (c i) by
        unfold c curvature
        field_simp]
  rw [abs_div,abs_of_pos hw]
  unfold c
  ring

theorem signal_limit : Tendsto (fun i => signal (ρ i) (H i) (t i)) atTop (𝓝 m) := by
  have hh := g.signal_small.add (((g.early.const_mul (a/2)).abs.mul_const (towerCost B 1 0)).add
    ((eps_limit g.size).mul_const (B 1)))
  simp only [mul_zero,abs_zero,zero_mul,zero_add] at hh
  refine residual_limit tendsto_const_nhds hh ?_
  filter_upwards [g.volume,g.state,g.dynamics] with i hn hd hc
  exact hc.signal_error hd.toLocalized hn

theorem signal_ne : ∀ᶠ i in atTop, signal (ρ i) (H i) (t i) ≠ 0 :=
  g.signal_limit.eventually_ne g.m_pos.ne'

def errorOp (H : Op N) (a m p t : ℝ) :=
  residual H t (direction N a m p t) - target N (variance m p) (curvature N a m t)

theorem error_limit :
    Tendsto (fun i => rms (ρ i) (errorOp (H i) a m p (t i)) /
      scale (n i) a m p (t i)) atTop (𝓝 0) := by
  have hh := g.relative.add g.envelope_limit
  rw [zero_add] at hh
  refine squeeze_zero' (Eventually.of_forall fun i => div_nonneg Ward.prepared_nonneg
    (g.scale_pos i).le) ?_ hh
  filter_upwards [g.volume,g.state,g.dynamics] with i hn hd hc
  rw [←add_div]
  exact div_le_div_of_nonneg_right (hc.error hd.toLocalized hn (variance m p)) (g.scale_pos i).le

end Regime

end Squeezing.TiltedSpin
