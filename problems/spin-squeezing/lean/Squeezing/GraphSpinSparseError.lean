module

public import Squeezing.GraphSpinSparseTorus

@[expose] public section

/-!
# Angular error in terms of the anisotropic field and the spin cost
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

variable {P : Mat N} {c : ℝ}

def error (B : Mat N) (r : ℝ) := gamma B r + r / Real.sqrt N

theorem error_nonneg (B : Mat N) (hr : 0 ≤ r) : 0 ≤ error B r :=
  add_nonneg (gamma_nonneg _ _) (by positivity)

theorem error_pos (B : Mat N) (hn : 0 < N) (hr : 0 < r) : 0 < error B r :=
  add_pos_of_nonneg_of_pos (gamma_nonneg _ _) (by positivity)

theorem regular_profile (h : Regular P c) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    profile P ⌊r⌋₊ ≤ Real.sqrt r := by
  apply profile_le
  intro I hi
  have hh : ∀ j, ∑ i, P i j ≤ 1 := by
    intro j
    simpa only [h.symm.apply j] using (h.rows j).le
  have ht := field_mass zero_le_one (h.nonneg hc) (fun i => (h.rows i).le) hh I
  rw [one_mul] at ht
  exact ht.trans (Real.sqrt_le_sqrt ((Nat.cast_le.mpr hi).trans (Nat.floor_le hr)))

theorem regular_error (h : Regular P c) (hn : 0 < N) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (J Jz : ℝ) :
    error (residual P Jz - residual P J) r ≤ (2*|Jz-J|+1)*r := by
  have hs := Real.one_le_sqrt.mpr (show 1 ≤ (N:ℝ) by exact_mod_cast hn)
  have hg := gamma_difference h J Jz r
  have hk := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (regular_profile h hc hr) (abs_nonneg (Jz-J)))
    (by norm_num : (0:ℝ)≤2)) (Real.sqrt_nonneg r)
  rw [error,add_mul,one_mul]
  have he : Real.sqrt r * (2 * (|Jz-J| * Real.sqrt r)) = 2 * |Jz-J| * r := by
    rw [←mul_assoc 2,mul_left_comm,Real.mul_self_sqrt hr]
  exact add_le_add ((hg.trans hk).trans_eq he) (div_le_self hr hs)

/-- The growth of the exchange cost and the improved growth of the angular error. -/
def costExponent (d : ℕ) (p : ℝ) := 1 - 2 * eta d p

def angularExponent (d : ℕ) (p : ℝ) := 1 - 2 * eta d p - 2 * eta d p ^ 2

theorem costExponent_pos (hd : 0 < d) (hs : (d:ℝ) < 2*p) : 0 < costExponent d p := by
  rw [costExponent]
  linarith only [eta_half hd hs]

theorem costExponent_eq (hd : 0 < d) (p : ℝ) :
    2*p = d*(1 + costExponent d p) := by
  rw [costExponent]
  linear_combination 2 * eta_mul hd p

theorem angularExponent_eq (d : ℕ) (p : ℝ) :
    -eta d p + costExponent d p * (1 + eta d p) = angularExponent d p := by
  rw [costExponent,angularExponent]
  ring

theorem angularExponent_le (hd : 0 < d) (hp : p < d) (hs : (d:ℝ) < 2*p) :
    costExponent d p - 1/2 ≤ angularExponent d p := by
  have hh := pow_le_pow_left₀ (eta_pos hd hp).le (eta_half hd hs).le 2
  rw [costExponent,angularExponent]
  linarith only [hh]

def sizeConstant (d : ℕ) (p J : ℝ) := Torus.coefficient d p J (costExponent d p)

theorem sizeConstant_pos (hd : 0 < d) (hs : (d:ℝ) < 2*p) (hJ : 0 ≤ J) :
    0 < sizeConstant d p J :=
  Torus.coefficient_pos hd hJ (costExponent_pos hd hs) p

def angularConstant (d : ℕ) (p J Jz : ℝ) :=
  (2 * |Jz-J| * spread d p) * sizeConstant d p J ^ (1+eta d p) + sizeConstant d p J

theorem angularConstant_pos (hd : 0 < d) (hp : p < d) (hs : (d:ℝ) < 2*p)
    (hJ : 0 ≤ J) (Jz : ℝ) : 0 < angularConstant d p J Jz := by
  have ha := spread_pos hd hp
  have hb := sizeConstant_pos hd hs hJ
  unfold angularConstant
  positivity

theorem torus_size (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L)
    (hp : 0 ≤ p) (hp' : p < d) (hs : (d:ℝ) < 2*p) (hz : 0 ≤ Jz) (hj : Jz ≤ J) :
    xxzCost (Torus.profile e p) J Jz ≤ sizeConstant d p J * (N:ℝ)^costExponent d p :=
  Torus.cost_power e hd hL hp hp' hz hj (costExponent_pos hd hs) (costExponent_eq hd p).le

theorem torus_error (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L)
    (hp : 0 ≤ p) (hp' : p < d) (hs : (d:ℝ) < 2*p) (hz : 0 ≤ Jz) (hj : Jz ≤ J) :
    error (residual (Torus.profile e p) Jz - residual (Torus.profile e p) J)
      (xxzCost (Torus.profile e p) J Jz) ≤
      angularConstant d p J Jz * (N:ℝ)^angularExponent d p := by
  have hn : 1 ≤ (N:ℝ) := by
    rw [site_count_real e]
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ L from by omega))
  have hn' := zero_lt_one.trans_le hn
  have ha := spread_pos hd hp'
  have hb := sizeConstant_pos hd hs (hz.trans hj)
  have he := eta_pos hd hp'
  have hr := torus_size e hd hL hp hp' hs hz hj
  rw [error,angularConstant,add_mul _ (sizeConstant d p J)]
  refine add_le_add ?_ ?_
  · have h₁ : 1 ≤ xxzCost (Torus.profile e p) J Jz := cost_one _ _ _
    refine (gamma_torus e hd hL hp hp' hs h₁ J Jz).trans
      ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (zero_le_one.trans h₁) hr (by positivity : 0 ≤ 1+eta d p))
        (by positivity)).trans_eq ?_)
    rw [Real.mul_rpow hb.le (by positivity),←Real.rpow_mul hn'.le,
      ←angularExponent_eq,Real.rpow_add hn']
    ring
  refine (div_le_div_of_nonneg_right hr (Real.sqrt_nonneg _)).trans ?_
  rw [Real.sqrt_eq_rpow,mul_div_assoc,←Real.rpow_sub hn']
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn (angularExponent_le hd hp' hs)) hb.le

end Squeezing.GraphSpin.Sparse
