module

public import Quench.Potts.RowPowers

/-!
# A power difference retaining almost the whole propagation

A comparison on one short part of an arc can control the entire
power. For k ≤ m ≤ d k the difference at the longer length costs
at most d times the difference at the shorter one, after removing
the remaining power of the larger root. This includes a zero root.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Arc

open Real

variable {x y R t E : ℝ} {m d k n : ℕ}

theorem residual_pow (hx : 0 ≤ x) (hx' : x ≤ 1) (d : ℕ) :
    1-x^d ≤ d*(1-x) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,Nat.cast_succ,add_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hx hx' (n := d)))
      (sub_nonneg.mpr hx')]

theorem residual_short (hx : 0 ≤ x) (hx' : x ≤ 1) (hm : m ≤ k*d) :
    1-x^m ≤ d*(1-x^k) := by
  refine (sub_le_sub_left (pow_le_pow_of_le_one hx hx' hm) (1:ℝ)).trans ?_
  rw [pow_mul]
  exact residual_pow (pow_nonneg hx _) (pow_le_one₀ hx hx') d

theorem peeled (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ R) (hk : k ≤ m)
    (hm : m ≤ k*d) :
    |x^m-y^m| ≤ d * R^(m-k) * |x^k-y^k| := by
  have h := hx.trans hxy
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy _)),
    abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy _))]
  rcases h.eq_or_lt with h₀|hp
  · rw [show x = y by linarith,sub_self,sub_self,mul_zero]
  let u := x/y
  have hu : 0 ≤ u := div_nonneg hx h
  have hu' : u ≤ 1 := (div_le_one hp).mpr hxy
  have he (j : ℕ) : y^j-x^j = y^j * (1-u^j) := by
    rw [mul_sub,mul_one,← mul_pow,show y*u = x from mul_div_cancel₀ _ hp.ne']
  calc
    _ = y^m * (1-u^m) := he _
    _ ≤ y^m * (d * (1-u^k)) := mul_le_mul_of_nonneg_left (residual_short hu hu' hm)
      (pow_nonneg h _)
    _ = d * y^(m-k) * (y^k-x^k) := by
      rw [he k,show y^m=y^(m-k)*y^k by rw [← pow_add,Nat.sub_add_cancel hk]]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h hy _) (Nat.cast_nonneg _))
      (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy _))

theorem power_peel (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ R) (hy' : y ≤ R)
    (hk : k ≤ m) (hm : m ≤ k*d) :
    |x^m-y^m| ≤ d * R^(m-k) * |x^k-y^k| := by
  rcases le_total x y with h|h
  · exact peeled hx h hy' hk hm
  rw [abs_sub_comm,abs_sub_comm (x^k)]
  exact peeled hy h hx' hk hm

theorem exponential_lag (hE : 0 ≤ E) (hk : 6 ≤ k) (ht : |t-k| ≤ 3) :
    |exp (-(k*E)) - exp (-(t*E))| ≤ 6/k := by
  have hk' : (6:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have hl : k/2 ≤ t := by linarith [(abs_le.mp ht).1]
  have hx : exp (-(k*E)) ≤ exp (-(k/2*E)) :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) hE))
  have hy : exp (-(t*E)) ≤ exp (-(k/2*E)) :=
    exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hl hE))
  refine (Cubic.exp_difference hx hy).trans ?_
  rw [show -(k*E)- -(t*E)=(t-k)*E by ring,abs_mul,abs_of_nonneg hE]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hE)
    (exp_pos _).le).trans ?_
  rw [exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) hp]
  linarith [add_one_le_exp (k/2 * E)]

theorem short_power_cost (hk : 1 ≤ k) (hn : k ≤ n) :
    27/(k:ℝ)^2 + k*(1/(n:ℝ))^3 ≤ 28/k := by
  have ht : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have hb := one_div_le_one_div_of_le hp (Nat.cast_le.mpr hn)
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hb 3) hp.le)) ?_
  field_simp
  linarith

end Quench.Potts.Arc
