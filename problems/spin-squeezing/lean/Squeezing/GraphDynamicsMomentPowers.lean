module

public import Squeezing.GraphDynamicsEvolution

@[expose] public section

/-!
# Powers of the shifted spin deficit on adjacent spin sectors
-/

noncomputable section
namespace Squeezing.GraphDynamics
open ChainOperators GraphSpin GuardHilbert HybridCasimir
open Mixed Velocity GraphEnergy
open scoped InnerProductSpace

variable {N L p k l m : ℕ} {R C U a b : ℝ} {A : Op N} {x : Space N}

theorem shifted_power (N : ℕ) (R : ℝ) (p : ℕ) :
    (shifted N R)^p = weight N (fun k => ((k:ℝ)+R)^p) := by
  apply ContinuousLinearMap.ext
  intro v
  apply P_ext
  intro k
  rw [P_weight]
  induction p with
  | zero => rw [pow_zero,pow_zero,one_apply_eq_self,Complex.ofReal_one,one_smul]
  | succ p ih =>
    rw [pow_succ',mul_apply_eq_comp,shifted,P_weight]
    change _ • P N k (((shifted N R)^p) v) = _
    rw [ih,smul_smul,←Complex.ofReal_mul,pow_succ']

theorem shifted_power_norm (R : ℝ) (p : ℕ) (v : Space N) :
    ‖((shifted N R)^p) v‖^2 =
      ∑ k ∈ Finset.range (N+1), (((k:ℝ)+R)^p)^2*‖P N k v‖^2 := by
  rw [shifted_power,norm_weight,moment]

theorem shifted_power_mono (hR : 0 ≤ R) (hU : R ≤ U) (p : ℕ) (v : Space N) :
    ‖((shifted N R)^p) v‖ ≤ ‖((shifted N U)^p) v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [shifted_power_norm,shifted_power_norm]
  apply Finset.sum_le_sum
  intro i _
  gcongr

theorem Below.shift_power (h : Below L x) (R : ℝ) (p : ℕ) :
    Below L (((shifted N R)^p) x) := by
  intro l hl
  rw [shifted_power,P_weight,h l hl,smul_zero]

theorem Controlled.enlarge (h : Controlled A R C) (hr : R ≤ U) :
    Controlled A U C := by
  refine ⟨h.radius.trans hr,h.scale,h.symm,h.band,fun v => (h.form v).trans ?_⟩
  rw [shifted_form,shifted_form]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_right hr (sq_nonneg _)) _) h.scale

theorem Coercive.enlarge (hc : Coercive A L R a b) (hr : 0 ≤ R) (hU : R ≤ U)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : Coercive A L U a (b+a) := by
  intro v hv
  have hh := hc v hv
  rw [shifted_form] at hh ⊢
  linarith only [hh,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU hb)
    (sq_nonneg ‖v‖),mul_nonneg (mul_nonneg ha hr) (sq_nonneg ‖v‖)]

theorem nearby_powers (hu : 0 < U) (hp : 2*((p:ℝ)+1) ≤ U)
    (h₁ : l ≤ k+2) (h₂ : k ≤ l+2) :
    |((l:ℝ)+U)^(p+1) - ((k:ℝ)+U)^(p+1)| ≤
      (U * Real.exp 1) * ((k:ℝ)+U)^p := by
  have ha : (l:ℝ) ≤ k + 2 := by exact_mod_cast h₁
  have hb : (k:ℝ) ≤ l + 2 := by exact_mod_cast h₂
  have hd : |((l:ℝ)+U)-((k:ℝ)+U)| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [ha,hb]
  have hr : max |(l:ℝ)+U| |(k:ℝ)+U| ≤ Real.exp (2/U) * ((k:ℝ)+U) := by
    rw [abs_of_pos (by positivity : 0 < (l:ℝ)+U),abs_of_pos (by positivity : 0 < (k:ℝ)+U)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (2/U)) (by positivity : 0 ≤ (k:ℝ)+U))
    have he : (2/U)*U = 2 := div_mul_cancel₀ _ hu.ne'
    rw [max_le_iff]
    constructor <;> linarith only [ha,he,show 0 ≤ 2/U*(k:ℝ) by positivity]
  have he : (Real.exp (2/U))^p ≤ Real.exp 1 := by
    rw [←Real.exp_nat_mul,Real.exp_le_exp,←mul_div_assoc,div_le_iff₀ hu]
    linarith only [hp]
  refine (abs_pow_sub_pow_le _ _ _).trans ?_
  rw [Nat.add_sub_cancel,Nat.cast_succ,mul_assoc U]
  have hh := pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hr p
  rw [mul_pow] at hh
  exact mul_le_mul ((mul_le_mul_of_nonneg_right hd (by positivity)).trans hp)
    (hh.trans (mul_le_mul_of_nonneg_right he (by positivity))) (by positivity) hu.le

end Squeezing.GraphDynamics
