module

public import Quench.Three.Characters.ThetaSeries

/-!
# Uniform estimates at the cusp for a shifted Gaussian series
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

theorem turn_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (turn x) ∞ᵢ (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have ht : Tendsto Complex.im ∞ᵢ atTop := tendsto_comap
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (ht.const_mul_atTop (show 0 < 2 * π * x from by positivity))
  exact h.congr fun z => by simp only [Function.comp_apply,turn_norm,neg_mul]

theorem power_pos {m : ℕ} (hm : m < 30) {n : ℤ} (hn : n ≠ 0) :
    8 < power m n := by
  have h : (60:ℝ)*n + m ≤ -31 ∨ 31 ≤ (60:ℝ)*n + m := by
    exact_mod_cast (by omega : 60*n + m ≤ -31 ∨ 31 ≤ 60*n + m)
  unfold power
  rcases h with h|h <;> nlinarith

def omitted (m : ℕ) (x : ℝ) (z : ℂ) (n : ℤ) :=
  if n=0 then (0:ℂ) else turn (power m n - x) z

theorem shifted_sum (m : ℕ) (x : ℝ) (hz : 0 < z.im) :
    Summable fun n : ℤ => turn (power m n - x) z := by
  simp_rw [turn_sub]
  exact (theta_summable m hz).div_const _

theorem omitted_sum (m : ℕ) (x : ℝ) (hz : 0 < z.im) :
    ∑' n, omitted m x z n = theta m z / turn x z - turn (power m 0 - x) z := by
  let g (n : ℤ) := turn (power m n-x) z
  have ho : (omitted m x z) = fun n => g n - (if n=0 then g 0 else 0) := by
    ext n
    by_cases h : n=0 <;> simp [g,omitted,h]
  rw [ho,Summable.tsum_sub (shifted_sum m x hz) (hasSum_ite_eq (0:ℤ) (g 0)).summable,tsum_ite_eq]
  unfold g
  simp_rw [turn_sub,tsum_div_const,theta]

theorem omitted_zero {m : ℕ} (hm : m < 30) {x : ℝ} (hx : x ≤ 8) :
    Tendsto (fun z => ∑' n, omitted m x z n) ∞ᵢ (𝓝 0) := by
  have h : Summable (fun n : ℤ => ‖turn (power m n - x) I‖) :=
    (shifted_sum m x (z := I) (by simp)).norm
  have ht : Tendsto Complex.im ∞ᵢ atTop := tendsto_comap
  have hh (n : ℤ) : Tendsto (fun z => omitted m x z n) ∞ᵢ (𝓝 ((fun _ => 0) n)) := by
    by_cases hn : n=0
    · simp [omitted,hn,tendsto_const_nhds]
    simpa only [omitted,ite_eq_right hn] using turn_zero (sub_pos.mpr (hx.trans_lt (power_pos hm hn)))
  have hb : ∀ᶠ z in ∞ᵢ, ∀ n, ‖omitted m x z n‖ ≤ ‖turn (power m n - x) I‖ := by
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with z hz
    intro n
    by_cases hn : n=0
    · simp [omitted,hn]
    rw [omitted,ite_eq_right hn,turn_norm,turn_norm,I_im,Real.exp_le_exp,neg_mul,neg_mul,neg_mul,
      neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hz (mul_nonneg (by positivity)
      (sub_nonneg.mpr (hx.trans (power_pos hm hn).le)))
  simpa using tendsto_tsum_of_dominated_convergence (g := fun _ => (0:ℂ)) h hh hb

theorem theta_lead {m : ℕ} (hm : m < 30) {x : ℝ} (hx : x ≤ 8) :
    Tendsto (fun z => theta m z / turn x z - turn (power m 0-x) z) ∞ᵢ (𝓝 0) := by
  refine (omitted_zero hm hx).congr' ?_
  filter_upwards [(show Tendsto Complex.im ∞ᵢ atTop from tendsto_comap).eventually
    (eventually_gt_atTop 0)] with z hz
  exact omitted_sum m x hz

end Quench.Potts.Three.Modular
end
