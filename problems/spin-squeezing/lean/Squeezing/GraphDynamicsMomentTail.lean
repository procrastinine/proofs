module

public import Squeezing.GraphDynamicsMomentFlow

@[expose] public section

/-!
# Uniform exponential tails for the truncated spin deficit
-/

noncomputable section
namespace Squeezing.GraphDynamics
open ChainOperators GraphSpin GuardHilbert HybridCasimir
open Mixed Velocity GraphEnergy
open scoped InnerProductSpace

variable {N L p k l m : ℕ} {R C U a b : ℝ} {A : Op N} {x : Space N}

def upperPart (N m : ℕ) := weight N fun k => if m ≤ k then 1 else 0

theorem Above.upper_fixed (hx : Above m x) : upperPart N m x = x := by
  apply P_ext
  intro k
  rw [upperPart,P_weight]
  by_cases h : m ≤ k
  · rw [ite_eq_left h,Complex.ofReal_one,one_smul]
  rw [hx k (lt_of_not_ge h),smul_zero]

theorem upperPart_bound (hR : 0 ≤ R) (m p : ℕ) (v : Space N) :
    ((m:ℝ)+R)^p * ‖upperPart N m v‖ ≤ ‖((shifted N R)^p) v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,upperPart,norm_weight,moment,Finset.mul_sum,shifted_power_norm]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases h : m ≤ k
  · rw [ite_eq_left h,one_pow,one_mul]
    gcongr
  rw [ite_eq_right h,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero]
  positivity

theorem Controlled.moment_tail (h : Controlled A R C) (hc : Coercive A L R a b)
    (ha : 0 < a) (hb : 0 ≤ b) (hx : Below 0 x) (m p : ℕ)
    (hr : 2 * momentBase C a b * (R+2*p) ≤ m+R) (t : ℝ) :
    ‖upperPart N m (propagator (restrict A L) t x)‖ ≤ (1/2:ℝ)^p * ‖x‖ := by
  have hR := zero_lt_one.trans_le h.radius
  have hh := (upperPart_bound hR.le m p _).trans (h.moment_bound hc ha hb hx p t)
  have hk := zero_lt_one.trans_le (momentBase_one h.scale ha hb)
  apply le_of_mul_le_mul_left _ (pow_pos (show 0 < (m:ℝ)+R by positivity) p)
  rw [←mul_assoc,←mul_pow]
  exact hh.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith only [hr]) p) (norm_nonneg _))

theorem Controlled.moment_overlap (h : Controlled A R C) (hc : Coercive A L R a b)
    (ha : 0 < a) (hb : 0 ≤ b) (hx : Below 0 x) {y : Space N} (hy : Above m y)
    (p : ℕ) (hr : 2 * momentBase C a b * (R+2*p) ≤ m+R) (t : ℝ) :
    ‖⟪y,propagator (restrict A L) t x⟫_ℂ‖ ≤
      (1/2:ℝ)^p * ‖y‖ * ‖x‖ := by
  have hs : (upperPart N m).toLinearMap.IsSymmetric := weight_symm _ _
  conv_lhs => rw [←hy.upper_fixed,hs.apply_clm]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [mul_comm ((1/2:ℝ)^p),mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.moment_tail hc ha hb hx m p hr t) (norm_nonneg _)

theorem Controlled.exponential_tail (h : Controlled A R C) (hc : Coercive A L R a b)
    (ha : 0 < a) (hb : 0 ≤ b) (hx : Below 0 x) (m : ℕ)
    (hm : 4 * momentBase C a b * R ≤ m+R) (t : ℝ) :
    ‖upperPart N m (propagator (restrict A L) t x)‖ ≤
      (1/2:ℝ)^⌊((m:ℝ)+R)/(8*momentBase C a b)⌋₊ * ‖x‖ := by
  have hR := zero_lt_one.trans_le h.radius
  have hk := zero_lt_one.trans_le (momentBase_one h.scale ha hb)
  apply h.moment_tail hc ha hb hx m
  have hf := Nat.floor_le (show 0 ≤ ((m:ℝ)+R)/(8*momentBase C a b) by positivity)
  rw [le_div_iff₀ (by positivity)] at hf
  linarith only [hf,hm]

end Squeezing.GraphDynamics
