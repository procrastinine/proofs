module

public import Squeezing.RadiusInitial
public import Squeezing.RadiusRemainder
public import Squeezing.RadiusRowNorm

@[expose] public section

/-!
# The longitudinal torque error on the polarized trajectory
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

def budget (K F t : ℝ) := growth K * F * (1+|t|)^2

theorem budget_one (hb : Mixer B Δ K) (hf : 1 ≤ F) (t : ℝ) :
    1 ≤ budget K F t := by
  rw [budget]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (growth_lo hb) hf)
    (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg t)))

theorem budget_mean (ha : Averages A d) (hb : Mixer B Δ K) (t : ℝ) :
    expval (M N (N*d)) (flow (profile A B) Δ t (plusX N)) ≤ budget K (N*d) t := by
  refine (eval_le_norm _ _).trans ?_
  rw [flow_norm,plusX_norm,one_mul]
  exact polarized_M ha hb t

theorem budget_weight (ha : Averages A d) (hb : Mixer B Δ K) (t : ℝ) :
    ‖M N (N*d) (G (profile A B) Δ (N*d) (flow (profile A B) Δ t (plusX N)))‖ ≤
      20*K*(N*d) * budget K (N*d) t := by
  exact (polarized_MG ha hb t).trans_eq (by rw [budget]; ring)

theorem row_pol_of_mass (ha : Averages A d) (hb : Mixer B Δ K) (t : ℝ)
    (P' : Op N) (hP : ∀ v, ‖P' v‖^2 ≤ ∑ i, mass (field A Z) (count A i v)) :
    ‖P' (flow (profile A B) Δ t (plusX N))‖ ≤
      7*K * (Real.sqrt N * d) * budget K (N*d) t := by
  let P := budget K (N*d) t
  let v := flow (profile A B) Δ t (plusX N)
  have hp : 1 ≤ P := budget_one hb ha.scale t
  have hp' : 0 ≤ P := zero_le_one.trans hp
  have hk := hb.positive
  have hd := ha.positive
  have hf := ha.scale
  have h1 : ‖M N (N*d) v‖ ≤ P := polarized_M ha hb t
  have h2 : ‖M N (N*d) (G (profile A B) Δ (N*d) v)‖ ≤ 20*K*(N*d)*P :=
    budget_weight ha hb t
  have h3 : expval (M N (N*d)) v ≤ (N*d)*P^2 := by
    refine (budget_mean ha hb t).trans ?_
    exact le_trans (le_self_pow₀ hp (by decide : 2 ≠ 0))
      (le_mul_of_one_le_left (sq_nonneg P) hf)
  change ‖P' v‖ ≤ 7*K*(Real.sqrt N*d)*P
  apply le_of_sq_le_sq _ (by positivity)
  refine (residual_row_bound ha hb v P' (hP v)).trans ?_
  have h4 := add_le_add (mul_le_mul h1 h2 (norm_nonneg _) hp')
    (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2*K))
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2*K*d)
  rw [mul_pow,mul_pow,mul_pow (Real.sqrt (N:ℝ)),Real.sq_sqrt (by positivity)]
  linarith only [h5,show 0 ≤ (N:ℝ) * d^2 * K^2 * P^2 by positivity]

theorem row_pol (ha : Averages A d) (hb : Mixer B Δ K) (t : ℝ) :
    ‖pair B (field A Z) (count A) (flow (profile A B) Δ t (plusX N))‖ ≤
      7*K * (Real.sqrt N * d) * budget K (N*d) t :=
  row_pol_of_mass ha hb t _ (row_norm hb A z_axis (count A))

theorem diagonal_pol_of_abs (ha : Averages A d) (hb : Mixer B Δ K) (t : ℝ)
    {a : Fin N → ℝ} (hd' : ∀ i, |a i| ≤ d) :
    ‖row Y a (flow (profile A B) Δ t (plusX N))‖ ≤
      2*K * (Real.sqrt N * d) * budget K (N*d) t := by
  have hp := budget_one hb ha.scale t
  have hp' := zero_le_one.trans hp
  have hk := hb.positive
  have hd := ha.positive
  apply le_of_sq_le_sq _ (by positivity)
  refine (signed_field ha hd' _).trans ?_
  rw [mul_pow,mul_pow,mul_pow (Real.sqrt (N:ℝ)),Real.sq_sqrt (by positivity)]
  have h1 := (budget_mean ha hb t).trans ((le_self_pow₀ hp (by decide : 2 ≠ 0)).trans
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (n:=2) hb.one)))
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4*(N*d*d))).trans_eq (by ring)

theorem diagonal_pol (ha : Averages A d) (hb : Mixer B Δ K) (t : ℝ) :
    ‖row Y (fun i => profile A B i i) (flow (profile A B) Δ t (plusX N))‖ ≤
      2*K * (Real.sqrt N * d) * budget K (N*d) t :=
  diagonal_pol_of_abs ha hb t (profile_diag ha hb)

theorem torque_error (ha : Averages A d) (hb : Mixer B Δ K) (t : ℝ) :
    ‖residual (profile A B) Δ (flow (profile A B) Δ t (plusX N))‖ ≤
      16*K^2 * Real.sqrt N * d * budget K (N*d) t := by
  refine (residual_norm ha hb _).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (row_pol ha hb t) (by norm_num : (0:ℝ) ≤ 2))
    (diagonal_pol ha hb t)) hb.positive.le).trans_eq (by ring)

end Squeezing.Radius
