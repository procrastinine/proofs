import Kpz.ThermalPressure.LazyGap
import Kpz.ThermalPressure.JointRate
import Kpz.Profile.WaveAbelDecay

/-!
# From physical weak decay to the cutoff estimate
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

open Joint Real Kpz.Profile.Cut

variable {x y : G.form.H} {P D K L M H U : ℝ}

lemma mean_contract (j : ℕ) (x : G.form.H) :
    ‖(meanShift G.equilibrium ^ j) x‖ ≤ ‖x‖ := by
  induction j with
  | zero => rw [pow_zero]; exact le_rfl
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp]
    let y := (meanShift G.equilibrium ^ j) x
    change ‖(1/2:ℂ) • (y + G.equilibrium.T 1 y)‖ ≤ _
    rw [norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
    rw [LinearIsometry.norm_map]
    change ‖y‖ ≤ _ at ih
    linarith

/-- The initial norm and the time needed to lose a polynomial
prefactor are estimated separately. -/
theorem Relaxed.decays (hx : Relaxed G x M D) (hl : x ∈ leftSpace G)
    (hD : 1 ≤ D) (hU : 1 ≤ U) (hd : D ≤ H*U)
    (hM : 0 ≤ M) (hm : M ≤ L^2) (hL : 1 ≤ L)
    (hP : 1 ≤ P) (hH : 1 ≤ H) (hn : ‖x‖ ≤ H*P)
    (hk : H^2 * Real.exp 2 ≤ K) (hlog : 32*H^2*(1+log L) ≤ K) :
    Decays G.equilibrium K U P x := by
  have hu : 0 < U := by linarith
  have hh : 0 < H := by linarith
  have hb : 1 ≤ H*P := one_le_mul_of_one_le_of_one_le hH hP
  intro j
  have ha := (norm_inner_le_norm (𝕜:=ℂ) x ((meanShift G.equilibrium ^ j) x)).trans
    ((mul_le_mul_of_nonneg_left (mean_contract j x) (norm_nonneg x)).trans
      ((mul_self_le_mul_self (norm_nonneg x) hn).trans_eq (by rw [← sq,mul_pow])))
  have h₀ : ‖x‖ * M ≤ H^2 * P^2 * L^2 := by
    rw [← mul_pow]
    exact mul_le_mul (hn.trans (by nlinarith)) hm hM (sq_nonneg _)
  have hf : -(j:ℝ)/(32*D^2) ≤ -(j:ℝ)*(32*H^2)⁻¹/U^2 := by
    rw [← div_eq_mul_inv,div_div,neg_div,neg_div,neg_le_neg_iff, mul_assoc,← mul_pow]
    have : 0 < D := by linarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
  have he := Abel.geometric_of_two_bounds (c := (32*H^2)⁻¹) (by positivity) hL hu
    (by positivity) ha ((hx.exp hD hM j hl).trans (mul_le_mul h₀
      (exp_le_exp.mpr hf) (by positivity) (by positivity)))
  have hkp : 0 < K := lt_of_lt_of_le (by positivity) hk
  have hl' : 0 < 1+log L := by linarith [Real.log_nonneg hL]
  refine he.trans (div_le_div₀ (by positivity) ?_ (by positivity) ?_)
  · norm_num
    exact (show _ = H^2 * Real.exp 2 * P^2 by ring).le.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _))
  · apply pow_le_pow_left₀ (by positivity)
    rw [← one_div (32*H^2),div_div,one_div]
    apply add_le_add_right
    exact inv_anti₀ (by positivity) ((show _ = 32*H^2*(1+log L)*U^2 by ring).le.trans (by gcongr))

end HalfLine

end Kpz.ThermalPressure
