module

public import Squeezing.TiltedSpinError

@[expose] public section

/-!
# Leading covariance of the interacting detector

In the coordinates set by the deterministic readout direction, the
noise tends to the predicted width and its cross term with the
normalized charge vanishes.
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

def readout (H : Op N) (a m p t : ℝ) := residual H t (direction N a m p t)

namespace Regime

variable (g : Regime ρ H m p a B t E)
include g

theorem readout_norm :
    Tendsto (fun i => rms (ρ i) (readout (H i) a m p (t i)) /
      scale (n i) a m p (t i)) atTop (𝓝 1) := by
  refine residual_limit (g.target_norm (fun i => curvature (n i) a m (t i))) g.error_limit ?_
  filter_upwards [g.state] with i hd
  change |rms (ρ i) (readout (H i) a m p (t i)) / scale (n i) a m p (t i) -
    rms (ρ i) (target (n i) (variance m p) (curvature (n i) a m (t i))) /
      scale (n i) a m p (t i)| ≤ _
  rw [←sub_div,abs_div,abs_of_pos (g.scale_pos i)]
  exact div_le_div_of_nonneg_right (Ward.prepared_reverse hd.positive) (g.scale_pos i).le

theorem readout_variance :
    Tendsto (fun i => mean (ρ i) (readout (H i) a m p (t i)^2) /
      scale (n i) a m p (t i)^2) atTop (𝓝 1) := by
  have ht := g.readout_norm.pow 2
  rw [one_pow] at ht
  refine ht.congr' ?_
  filter_upwards [g.state] with i hd
  rw [div_pow,readout,mean_square_rms hd.toDensity (residual_star _ _ _)]

theorem readout_cross :
    Tendsto (fun i => mean (ρ i) (readout (H i) a m p (t i)*dz (n i)) /
      scale (n i) a m p (t i)) atTop (𝓝 0) := by
  have hh := g.error_limit.mul g.charge_norm
  rw [zero_mul] at hh
  refine residual_limit (g.target_cross (fun i => curvature (n i) a m (t i))) hh ?_
  filter_upwards [g.state] with i hd
  change |mean (ρ i) (readout (H i) a m p (t i)*dz (n i))/scale (n i) a m p (t i) -
    mean (ρ i) (target (n i) (variance m p) (curvature (n i) a m (t i))*dz (n i)) /
      scale (n i) a m p (t i)| ≤ _
  rw [←sub_div,abs_div,abs_of_pos (g.scale_pos i),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (residual_correlation hd.toDensity
    (residual_star _ _ _) (target_star _ _ _)) (g.scale_pos i).le

theorem determinant :
    Tendsto (fun i => gramDet (ρ i) (H i) (t i) (direction (n i) a m p (t i)) /
      scale (n i) a m p (t i)^2) atTop (𝓝 (variance m p)) := by
  have hh := (g.readout_variance.mul g.second).sub (g.readout_cross.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0),sub_zero,one_mul] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [gramDet,readout,div_mul_eq_mul_div,div_pow,sub_div]

theorem norm_direction :
    Tendsto (fun i => (1+direction (n i) a m p (t i)^2)/t i^2) atTop (𝓝 ((a*m)^2)) := by
  have hh := (g.late.inv_tendsto_atTop.pow 2).add (g.direction_time.pow 2)
  rw [zero_pow (by decide : 2 ≠ 0),zero_add] at hh
  exact hh.congr' (Eventually.of_forall fun i => by dsimp only; rw [Pi.inv_apply,inv_pow,div_pow,add_div,one_div])

theorem trace_limit :
    Tendsto (fun i => gramTrace (ρ i) (H i) (t i) (direction (n i) a m p (t i)) / t i^2)
      atTop (𝓝 ((a*m)^2*variance m p)) := by
  have hh := ((g.readout_variance.mul (g.scale_time.pow 2)).add
    ((((g.direction_time.const_mul 2).mul g.readout_cross)).mul g.scale_time)).add
      (g.norm_direction.mul g.second)
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [g.time] with i hi
  have hp := g.scale_pos i
  unfold gramTrace readout
  field_simp

theorem trace_pos :
    ∀ᶠ i in atTop, 0 < gramTrace (ρ i) (H i) (t i) (direction (n i) a m p (t i)) := by
  have hp := mul_pos (sq_pos_of_ne_zero (mul_ne_zero g.twist g.m_pos.ne')) g.v_pos
  filter_upwards [g.time,g.trace_limit.eventually (lt_mem_nhds hp)] with i hi he
  exact (div_pos_iff_of_pos_right (sq_pos_of_pos hi)).mp he

end Regime

end Squeezing.TiltedSpin
