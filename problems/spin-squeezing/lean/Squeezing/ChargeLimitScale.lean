module

public import Squeezing.ChargeLimitMass

@[expose] public section

/-!
# The tail scale for polarizations that can depend on size
-/

noncomputable section
namespace Squeezing.ChargeLimit
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity hiding prepared
open Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
open GibbsSymmetry Exchange FieldRotation HybridProduct SignedReadout ThermalTail SpinBath OAT
open Filter
open scoped Topology
variable {N : ℕ} {σ L R A B G T U F H : Op N} {p x h s t b z C u v q : ℝ}

variable {a c r l : ℝ}

def threshold (a l : ℝ) := Real.sqrt (a*Real.log l)

theorem threshold_sq (ha : 0 < a) (hl : 1 < l) : threshold a l ^ 2 = a*Real.log l :=
  Real.sq_sqrt (mul_nonneg ha.le (Real.log_pos hl).le)

theorem threshold_top (ha : 0 < a) :
    Tendsto (threshold a) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.const_mul_atTop ha)

theorem threshold_low (ha : 0 < a) :
    Tendsto (fun x => threshold a x / Real.log x) atTop (𝓝 0) := by
  apply ((tendsto_const_nhds (x:=a)).div_atTop (threshold_top ha)).congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hh := Real.log_pos hx
  have hp : 0 < threshold a x := Real.sqrt_pos.mpr (mul_pos ha hh)
  rw [div_eq_div_iff hp.ne' hh.ne',←sq,threshold_sq ha hx]

theorem price_limit (ha : 0 < a) :
    Tendsto (fun x => price (threshold a x)/Real.log x) atTop (𝓝 (a/2)) := by
  have hl := ((threshold_low ha).const_mul 11).add
    ((tendsto_const_nhds (x:=97/2)).div_atTop Real.tendsto_log_atTop)
  rw [mul_zero,add_zero] at hl
  have ht := hl.const_add (a/2)
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hh := Real.log_pos hx
  rw [price]
  field_simp
  linear_combination -(threshold_sq ha hx)

theorem fourth_small (ha : 0 < a) :
    Tendsto (fun x => (threshold a x + 6)^4/x) atTop (𝓝 0) := by
  have hl := ((threshold_low ha).const_mul 12).add
    ((tendsto_const_nhds (x:=36)).div_atTop Real.tendsto_log_atTop)
  rw [mul_zero,add_zero] at hl
  have ht := hl.const_add a
  have hh : Tendsto (fun x => Real.log x / Real.sqrt x) atTop (𝓝 0) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have hu := (ht.mul hh).pow 2
  rw [mul_zero,zero_pow (by decide : 2 ≠ 0)] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have h := Real.log_pos hx
  have hx' := zero_lt_one.trans hx
  have he : a + (12 * (threshold a x/Real.log x) + 36/Real.log x) =
      (threshold a x+6)^2/Real.log x := by
    field_simp
    linear_combination -(threshold_sq ha hx)
  rw [he,div_mul_div_cancel₀ h.ne',div_pow,Real.sq_sqrt hx'.le,←pow_mul]

theorem tail_top (ha : 0 < a) (hb : a < 2) :
    Tendsto (fun l : ℝ => l * (Real.exp (-price (threshold a l))/2)) atTop atTop := by
  have he : 0 < 1-a/2 := by linarith only [hb]
  have ht := (tendsto_const_nhds (x:=1)).sub (price_limit ha)
  have hu := ht.pos_mul_atTop he Real.tendsto_log_atTop
  have hh := Real.tendsto_exp_atTop.comp hu
  refine (hh.atTop_div_const (by norm_num : (0:ℝ) < 2)).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with l hl
  have h := Real.log_pos hl
  change Real.exp ((1-price (threshold a l)/Real.log l)*Real.log l)/2 = _
  rw [sub_mul,one_mul,div_mul_cancel₀ _ h.ne',sub_eq_add_neg,Real.exp_add,
    Real.exp_log (zero_lt_one.trans hl),mul_div_assoc]

end Squeezing.ChargeLimit
