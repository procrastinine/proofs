module

public import Squeezing.TiltedSpinResidual

@[expose] public section

/-!
# Observation times before the first loss of polarization

The allowable perturbation of the translated spins is relative to the
predicted noise in the unnormalized detector. In particular, a fixed
bound times the elapsed time suffices throughout this interval.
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

def scale (N : ℕ) (a m p t : ℝ) := width (variance m p) (curvature N a m t)
def direction (N : ℕ) (a m p t : ℝ) := axis N a m (variance m p) t

structure Regime {n : ℕ → ℕ} (ρ H : ∀ i, Op (n i)) (m p a : ℝ) (B : ℕ → ℝ)
    (t E : ℕ → ℝ) : Prop extends Source ρ m p B where
  twist : a ≠ 0
  late : Tendsto t atTop atTop
  early : Tendsto (fun i => ε (n i)*t i) atTop (𝓝 0)
  dynamics : ∀ᶠ i in atTop, Comparison (ρ i) (H i) a (t i) (E i)
  relative : Tendsto (fun i => ε (n i)*E i/scale (n i) a m p (t i)) atTop (𝓝 0)

theorem residual_limit {f g e : ℕ → ℝ} {u : ℝ}
    (hg : Tendsto g atTop (𝓝 u)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, |f i-g i| ≤ e i) : Tendsto f atTop (𝓝 u) := by
  have hh : Tendsto (fun i => f i - g i) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) h he
  simpa only [sub_add_cancel,zero_add] using hh.add hg

theorem constant_error (d : Source ρ m p B) (a : ℝ) {R : ℝ}
    (ht : Tendsto t atTop atTop) (he : Tendsto (fun i => ε (n i)*t i) atTop (𝓝 0)) :
    Tendsto (fun i => ε (n i)*(R*|t i|)/scale (n i) a m p (t i)) atTop (𝓝 0) := by
  have hi := he.const_mul R
  rw [mul_zero] at hi
  refine (width_div_zero d.v_pos (fun i => curvature (n i) a m (t i)) hi).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  rw [scale,abs_of_pos hi]
  ring

namespace Regime

variable (g : Regime ρ H m p a B t E)
include g

theorem time : ∀ᶠ i in atTop, 0 < t i := g.late.eventually (eventually_gt_atTop _)

theorem scale_pos (i : ℕ) : 0 < scale (n i) a m p (t i) := width_pos g.v_pos _

theorem curve_time :
    Tendsto (fun i => curvature (n i) a m (t i)/t i) atTop (𝓝 0) := by
  have hh := (g.early.pow 2).const_mul (m*a^3/6)
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [g.time] with i hi
  rw [curvature,phase]
  field_simp

theorem direction_time :
    Tendsto (fun i => direction (n i) a m p (t i)/t i) atTop (𝓝 (a*m)) := by
  have hh := (tendsto_const_nhds (x:=a*m)).sub (g.curve_time.const_mul (3*variance m p))
  rw [mul_zero,sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [g.time] with i hi
  rw [direction,axis,shear,sub_div,mul_div_cancel_right₀ _ hi.ne',mul_div_assoc]

theorem scale_time :
    Tendsto (fun i => scale (n i) a m p (t i)/t i) atTop (𝓝 0) := by
  let v := variance m p
  have hh := (((g.late.inv_tendsto_atTop.pow 2).const_mul v).add
    (((g.curve_time.pow 2).const_mul 6).mul_const (v^3))).sqrt
  norm_num at hh
  refine hh.congr' ?_
  filter_upwards [g.time] with i hi
  rw [←Real.sqrt_sq (div_pos (g.scale_pos i) hi).le]
  congr 1
  rw [div_pow,div_pow,scale,width_sq g.v_pos]
  unfold v
  ring

theorem signal_small : Tendsto (fun i => ε (n i)*(ε (n i)*E i)) atTop (𝓝 0) := by
  have ht := (g.early.mul g.scale_time).mul g.relative
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [g.time] with i hi
  have hp := g.scale_pos i
  field_simp

end Regime

end Squeezing.TiltedSpin
