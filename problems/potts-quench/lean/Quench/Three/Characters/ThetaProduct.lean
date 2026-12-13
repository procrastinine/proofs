module

public import Quench.Three.Characters.ThetaAsymptotic

/-!
# First-order control of the Euler product at the cusp
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Modular

open Complex hiding eta
open scoped Real
open FourPhase ModularForm

variable {z : ℂ}

local notation "∞ᵢ" => (comap Complex.im (atTop : Filter ℝ))

def eulerProduct (q : ℂ) := ∏' n : ℕ, (1 - q ^ (n+1))

theorem eulerProduct_zero : eulerProduct 0 = 1 := by
  simp [eulerProduct]

theorem euler_product (z : ℂ) : euler z = eulerProduct (turn 1 z) := by
  rw [euler_eq,eulerProduct,turn,ofReal_one,mul_one]

theorem eulerProduct_diff : DifferentiableAt ℂ eulerProduct 0 :=
  differentiableOn_tprod_one_sub_pow.differentiableAt (Metric.ball_mem_nhds _ one_pos)

theorem euler_limit : Tendsto euler ∞ᵢ (𝓝 1) := by
  rw [← eulerProduct_zero]
  exact (eulerProduct_diff.continuousAt.tendsto.comp (turn_zero one_pos)).congr
    fun z => (euler_product z).symm

theorem euler_error {r : ℝ} (hr : -1 < r) :
    Tendsto (fun z => turn r z * (euler z - 1)) ∞ᵢ (𝓝 0) := by
  have hd := (continuousAt_dslope_same.mpr eulerProduct_diff).tendsto.comp (turn_zero one_pos)
  have h := (turn_zero (show 0 < r+1 by linarith)).mul hd
  rw [zero_mul] at h
  refine h.congr fun z => ?_
  rw [turn_add,Function.comp_apply,mul_assoc,euler_product]
  have he := sub_smul_dslope eulerProduct 0 (turn 1 z)
  rw [sub_zero,smul_eq_mul,eulerProduct_zero] at he
  rw [he]

theorem strand_lead {m : ℕ} (hm : m < 30) {x : ℝ} (hx : x ≤ 8) (hx' : x-1 < power m 0) :
    Tendsto (fun z => theta m z / turn x z / euler z - turn (power m 0-x) z) ∞ᵢ (𝓝 0) := by
  have h := ((theta_lead hm hx).sub (euler_error
    (show -1 < power m 0 - x by linarith))).div euler_limit one_ne_zero
  rw [sub_zero,zero_div] at h
  refine h.congr' ?_
  filter_upwards [(show Tendsto Complex.im ∞ᵢ atTop from tendsto_comap).eventually
    (eventually_gt_atTop 0)] with z hz
  have he : euler z ≠ 0 := eta_tprod_ne_zero hz
  rw [Pi.div_apply]
  field_simp
  ring

theorem strand_error {m : ℕ} (hm : m < 30) :
    Tendsto (fun z => strand m z - turn (power m 0 - 1/24) z) ∞ᵢ (𝓝 0) := by
  have h := strand_lead hm (show (1:ℝ)/24 ≤ 8 by norm_num)
    (by unfold power;nlinarith [sq_nonneg ((60:ℝ)*(0:ℤ) + m)])
  exact h.congr fun z => by rw [strand,eta_eq,div_div]

end Quench.Potts.Three.Modular
end
