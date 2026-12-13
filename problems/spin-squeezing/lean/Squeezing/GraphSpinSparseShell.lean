module

public import Squeezing.GraphSpinSparseFields
public import Squeezing.GraphEnergyTorusCost

@[expose] public section

/-!
# Near and far power-law tails at an arbitrary radius on the torus
-/

noncomputable section
namespace Squeezing.GraphSpin.Sparse
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange TowerIdentity
open scoped InnerProductSpace

variable {N l k R : ℕ} {B : Mat N} {b : ℝ} {I J : Finset (Fin N)}

open Finset
open GraphEnergy.Torus (Point radius weight weight_nonneg weight_square mass mass_pos mass_lower
  profile_apply inside inside_full shell dyadic ratio ratio_below ratio_above ratio_power
  rising depth depth_lower site_count site_count_real lower lower_pos side_two side_pos)
variable {d L : ℕ} [NeZero L] {p q r x y a Jz J : ℝ}

def innerConstant (d : ℕ) (p : ℝ) :=
  (8:ℝ)^d * (1 + (ratio d p - 1)⁻¹) * (2:ℝ)^((d:ℝ)-p)

def outerConstant (d : ℕ) (p : ℝ) := (8:ℝ)^d / (1-ratio d p)

theorem inner_pos (h : p < d) : 0 < innerConstant d p := by
  have hh := sub_pos.mpr (ratio_above h)
  unfold innerConstant
  positivity

theorem outer_pos (h : (d:ℝ) < p) : 0 < outerConstant d p :=
  div_pos (by positivity) (sub_pos.mpr (ratio_below h))

theorem inside_bound (d L : ℕ) [NeZero L] (hp : 0 ≤ p) (h : p < d) (hr : 1 ≤ r) :
    inside d L p r ≤ innerConstant d p * r^((d:ℝ)-p) := by
  obtain ⟨n,hn,h₁⟩ := exists_nat_pow_near hr (by norm_num : (1:ℝ) < 2)
  have hb : Torus.ball d L r ⊆ Torus.ball d L (2^(n+1)) :=
    fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.trans h₁.le⟩
  have hi : inside d L p r ≤ inside d L p (2^(n+1)) :=
    sum_le_sum_of_subset_of_nonneg hb fun x _ _ => weight_nonneg _ _
  have hh := rising (ratio_above h) (n+1)
  refine ((hi.trans (dyadic d L hp (n+1))).trans
    (mul_le_mul_of_nonneg_left hh (by positivity))).trans ?_
  have ht := sub_pos.mpr (ratio_above h)
  have h₂ : (2:ℝ)^(n+1) ≤ 2*r := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left hn (by norm_num)
  have hr' := zero_lt_one.trans_le hr
  rw [ratio_power,←mul_assoc,innerConstant,mul_assoc _ _ (r^((d:ℝ)-p)),
    ←Real.mul_rpow (by positivity) hr'.le]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) h₂ (sub_nonneg.mpr h.le)) (by positivity)

theorem outer_identity (h : (d:ℝ) < p) :
    outerConstant d p * ratio d p + (8:ℝ)^d = outerConstant d p := by
  have hh := sub_pos.mpr (ratio_below h)
  rw [outerConstant]
  field_simp
  ring

theorem outside_partial (d L : ℕ) [NeZero L] (h : (d:ℝ) < p) (hr : 1 ≤ r) (n : ℕ) :
    inside d L p (2^n*r) - inside d L p r ≤ outerConstant d p * r^((d:ℝ)-p) := by
  induction n generalizing r with
  | zero =>
    rw [pow_zero,one_mul,sub_self]
    exact mul_nonneg (outer_pos h).le (Real.rpow_nonneg (zero_le_one.trans hr) _)
  | succ n ih =>
    have hh := ih (by linarith only [hr] : 1 ≤ 2*r)
    rw [Real.mul_rpow (by norm_num) (zero_le_one.trans hr)] at hh
    have hi := congrArg (fun z => z * r^((d:ℝ)-p)) (outer_identity h)
    change (outerConstant d p * (2:ℝ)^((d:ℝ)-p) + (8:ℝ)^d) * _ = _ at hi
    rw [pow_succ,mul_assoc]
    linarith only [hh,hi,shell d L ((Nat.cast_nonneg d).trans h.le) hr]

theorem outside_bound (d L : ℕ) [NeZero L] (h : (d:ℝ) < p) (hr : 1 ≤ r) :
    mass d L p - inside d L p r ≤ outerConstant d p * r^((d:ℝ)-p) := by
  have hx : (d:ℝ)*L ≤ 2^(depth d L)*r :=
    (depth_lower d L).trans (le_mul_of_one_le_right (by positivity) hr)
  rw [inside_full p hx]
  exact outside_partial d L h hr _


end Squeezing.GraphSpin.Sparse
