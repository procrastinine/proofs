module

public import Squeezing.GraphEnergyTorusShell

@[expose] public section

/-!
# Three regimes for the lattice sum

Below dimension d the mass has order L raised to d minus the
decay exponent. At d it is bounded by a constant times the dyadic
depth, and above d it is bounded independently of L.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Torus
open Finset

variable {d L : ℕ} {p q : ℝ}

theorem rising (hq : 1 < q) (n : ℕ) :
    1+∑ k ∈ range n, q^k ≤ (1+(q-1)⁻¹)*q^n := by
  have hp := sub_pos.mpr hq
  have hh : (∑ k ∈ range n, q^k) ≤ (q-1)⁻¹*q^n := by
    rw [inv_mul_eq_div,le_div_iff₀ hp,geom_sum_mul]
    linarith
  rw [add_mul,one_mul]
  exact add_le_add (one_le_pow₀ hq.le) hh

theorem falling (hq : 0 ≤ q) (hq' : q < 1) (n : ℕ) :
    1+∑ k ∈ range n, q^k ≤ 1+(1-q)⁻¹ := by
  refine add_le_add le_rfl ?_
  rw [←one_div,le_div_iff₀ (sub_pos.mpr hq'),←neg_sub,mul_neg,geom_sum_mul]
  linarith only [pow_nonneg hq n]

def slowConstant (d : ℕ) (p : ℝ) :=
  (8:ℝ)^d*(1+(ratio d p-1)⁻¹)*(2*d:ℝ)^((d:ℝ)-p)

def fastConstant (d : ℕ) (p : ℝ) :=
  (8:ℝ)^d*(1+(1-ratio d p)⁻¹)

theorem ratio_above (h : p < d) : 1 < ratio d p :=
  Real.one_lt_rpow (by norm_num) (sub_pos.mpr h)

theorem ratio_below (h : (d:ℝ) < p) : ratio d p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr h)

theorem slow_pos (hd : 0 < d) (h : p < d) : 0 < slowConstant d p := by
  have hh := sub_pos.mpr (ratio_above h)
  unfold slowConstant
  positivity

theorem fast_pos (h : (d:ℝ) < p) : 0 < fastConstant d p := by
  have hh := sub_pos.mpr (ratio_below h)
  unfold fastConstant
  positivity

theorem ratio_power (n d : ℕ) (p : ℝ) :
    (ratio d p)^n = ((2:ℝ)^n)^((d:ℝ)-p) := by
  rw [ratio,←Real.rpow_natCast_mul (by norm_num),mul_comm (n:ℝ),
    Real.rpow_mul_natCast (by norm_num)]

variable [NeZero L]

theorem mass_slow (hd : 0 < d) (hL : 2 ≤ L) (hp : 0 ≤ p) (h : p < d) :
    mass d L p ≤ slowConstant d p * (L:ℝ)^((d:ℝ)-p) := by
  refine (mass_dyadic d L hp).trans ?_
  have hh := rising (ratio_above h) (depth d L)
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (8:ℝ)^d)).trans ?_
  rw [ratio_power,←mul_assoc,slowConstant,mul_assoc _ _ ((L:ℝ)^((d:ℝ)-p)),
    ←Real.mul_rpow (by positivity) (by positivity)]
  have ht := sub_pos.mpr (ratio_above h)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (depth_upper hd hL) (sub_nonneg.mpr h.le)) (by positivity)

theorem mass_fast (L : ℕ) [NeZero L] (h : (d:ℝ) < p) :
    mass d L p ≤ fastConstant d p := by
  have hp := (Nat.cast_nonneg d).trans h.le
  exact (mass_dyadic d L hp).trans (mul_le_mul_of_nonneg_left
    (falling (show 0 ≤ ratio d p by unfold ratio; positivity) (ratio_below h) _) (by positivity))

theorem mass_border (d L : ℕ) [NeZero L] :
    mass d L d ≤ (8:ℝ)^d*(1+depth d L) := by
  have hh := mass_dyadic d L (Nat.cast_nonneg d)
  simpa [ratio] using hh

theorem mass_interpolate (hp : p ≤ q) :
    mass d L p ≤ ((d:ℝ)*L)^(q-p) * mass d L q := by
  rw [mass,mass,Finset.mul_sum]
  apply sum_le_sum
  intro x _
  by_cases hx : x = 0
  · rw [hx,weight_zero,weight_zero,mul_zero]
  have hr := zero_lt_one.trans_le (radius_lower hx)
  rw [weight,weight,ite_eq_right hx,ite_eq_right hx]
  have ht := Real.rpow_le_rpow hr.le (radius_upper x) (sub_nonneg.mpr hp)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right ht
    (Real.rpow_nonneg hr.le (-q)))
  rw [←Real.rpow_add hr,show q-p+ -q = -p by ring]

end Squeezing.GraphEnergy.Torus
