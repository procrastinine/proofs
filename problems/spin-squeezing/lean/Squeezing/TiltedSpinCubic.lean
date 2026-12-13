module

public import Squeezing.TiltedSpinQuench
public import Squeezing.ProductCostOptimum

@[expose] public section

/-!
# The clock and the limiting readout curve

Dividing the prepared magnetization by the transverse standard
deviation gives the argument of the mixed-product cost formula. The
same standard deviation rescales physical time.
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

def step (N : ℕ) := (N:ℝ)^(1/3:ℝ)
def polar (m p : ℝ) := m/Real.sqrt (variance m p)
def speed (a m p : ℝ) := |a| * Real.sqrt (variance m p)
def clock (a m p : ℝ) := Optimal.angle (polar m p) / speed a m p
def optimum (m p : ℝ) := Optimal.minimum (polar m p)

theorem step_pos (hn : 0 < N) : 0 < step N := by unfold step; positivity

theorem step_cube (N : ℕ) : step N ^ 3 = N := by
  rw [step,←Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem step_sq (N : ℕ) : step N ^ 2 = (N:ℝ)^(2/3:ℝ) := by
  rw [step,←Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem step_root (N : ℕ) : step N * Real.sqrt (step N) = Real.sqrt N := by
  have h : 0 ≤ step N := by unfold step; positivity
  rw [←Real.sqrt_sq h,←Real.sqrt_mul (sq_nonneg _)]
  rw [Real.sqrt_sq h,←pow_succ,step_cube]

theorem step_top (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => step (n i)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (1/3:ℝ))).comp
    (tendsto_natCast_atTop_atTop.comp hn)

theorem polar_pos (hm : 0 < m) (hp : 0 < p) : 0 < polar m p :=
  div_pos hm (Real.sqrt_pos.mpr (variance_pos hm hp))

theorem speed_pos (hm : 0 < m) (hp : 0 < p) (ha : a ≠ 0) : 0 < speed a m p :=
  mul_pos (abs_pos.mpr ha) (Real.sqrt_pos.mpr (variance_pos hm hp))

theorem clock_pos (hm : 0 < m) (hp : 0 < p) (ha : a ≠ 0) : 0 < clock a m p :=
  div_pos (Optimal.angle_pos (polar_pos hm hp)) (speed_pos hm hp ha)

theorem optimum_value (hm : 0 < m) (hp : 0 < p) :
    optimum m p = (3:ℝ)^(2/3:ℝ)/(2*(m/Real.sqrt (variance m p))^(10/3:ℝ)) :=
  ProductCost.minimum_value (polar_pos hm hp)

theorem clock_value (hm : 0 < m) (hp : 0 < p) (ha : a ≠ 0) :
    clock a m p ^ 6 = 3/(a^6*m^2*variance m p^2) := by
  have hv := variance_pos hm hp
  have hh := Optimal.angle_six (polar_pos hm hp)
  rw [polar,div_pow,Real.sq_sqrt hv.le] at hh
  rw [clock,div_pow,speed,mul_pow,Even.pow_abs (by decide : Even (6:ℕ)),
    show (6:ℕ) = 2*3 by decide,pow_mul (Real.sqrt _),Real.sq_sqrt hv.le,polar]
  field_simp at hh ⊢
  linarith only [hh]

theorem rescaled (hn : 0 < N) (hm : 0 < m) (hp : 0 < p) (ha : a ≠ 0)
    {t : ℝ} (ht : 0 < t) :
    step N ^ 2 * prediction N a m p t =
      coefficient (polar m p) (speed a m p * (t / step N)) := by
  have hv := variance_pos hm hp
  have hs := step_pos hn
  rw [prediction_eq hn hm hp ha ht,coefficient,polar,speed,div_pow,mul_pow,mul_pow,
    sq_abs,Real.sq_sqrt hv.le,mul_pow _ _ 4,mul_pow _ _ 4,
    Even.pow_abs (by decide : Even (4:ℕ)),
    show Real.sqrt (variance m p) ^ 4 = variance m p ^ 2 by
      rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt hv.le],
    div_pow m _ 2,Real.sq_sqrt hv.le,←step_cube N]
  field_simp

theorem cubic_early (hn : Tendsto n atTop atTop) {x : ℝ}
    (ht : Tendsto (fun i => t i / step (n i)) atTop (𝓝 x)) :
    Tendsto (fun i => t i / Real.sqrt (n i)) atTop (𝓝 0) := by
  refine (ht.div_atTop (Real.tendsto_sqrt_atTop.comp (step_top hn))).congr'
    (Eventually.of_forall fun i => ?_)
  rw [Function.comp_apply,div_div,step_root]

theorem cubic_late (hn : Tendsto n atTop atTop) {x : ℝ} (hx : 0 < x)
    (ht : Tendsto (fun i => t i / step (n i)) atTop (𝓝 x)) :
    Tendsto t atTop atTop := by
  refine (ht.pos_mul_atTop hx (step_top hn)).congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  exact div_mul_cancel₀ _ (step_pos hi).ne'

theorem cubic_fixed (hn : Tendsto n atTop atTop) (x : ℝ) :
    Tendsto (fun i => x*step (n i)/step (n i)) atTop (𝓝 x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  exact (mul_div_cancel_right₀ _ (step_pos hi).ne').symm

end Squeezing.TiltedSpin
