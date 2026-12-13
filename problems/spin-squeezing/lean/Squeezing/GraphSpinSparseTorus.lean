module

public import Squeezing.GraphSpinSparseConvolution

@[expose] public section

/-!
# A torus power law acting on a sparse set of reversed spins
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

def eta (d : ℕ) (p : ℝ) := 1-p/d

def spread (d : ℕ) (p : ℝ) :=
  (innerConstant d p + Real.sqrt (outerConstant d (2*p))) / lower d p

theorem eta_pos (hd : 0 < d) (h : p < d) : 0 < eta d p :=
  sub_pos.mpr ((div_lt_one (by exact_mod_cast hd : (0:ℝ)<d)).mpr h)

theorem eta_half (hd : 0 < d) (h : (d:ℝ) < 2*p) : eta d p < 1/2 := by
  have hp : (1:ℝ)/2 < p/d :=
    (lt_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)).mpr (by linarith only [h])
  rw [eta]
  linarith only [hp]

theorem eta_mul (hd : 0 < d) (p : ℝ) : (d:ℝ)*eta d p = d-p := by
  rw [eta,mul_sub,mul_one,mul_div_cancel₀ _ (by exact_mod_cast hd.ne' : (d:ℝ)≠0)]

theorem spread_pos (hd : 0 < d) (h : p < d) : 0 < spread d p :=
  div_pos (add_pos_of_pos_of_nonneg (inner_pos h) (Real.sqrt_nonneg _)) (lower_pos hd _)

theorem mass_scale (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L) (hp : 0 ≤ p) :
    lower d p * (N:ℝ)^eta d p ≤ mass d L p := by
  rw [site_count_real e,←Real.rpow_natCast_mul (Nat.cast_nonneg _),eta_mul hd]
  exact mass_lower hd hL hp

theorem inner_scale (hd : 0 < d) (hx : 0 < x) (p : ℝ) :
    (x^(1/(d:ℝ)))^((d:ℝ)-p) = x^eta d p := by
  have hh : (0:ℝ) < d := by exact_mod_cast hd
  rw [←Real.rpow_mul hx.le]
  congr 1
  rw [eta]
  field_simp

theorem outer_scale (hd : 0 < d) (hx : 0 < x) (p : ℝ) :
    Real.sqrt ((x^(1/(d:ℝ)))^((d:ℝ)-2*p)) * x = x^(eta d p+1/2) := by
  have hh : (0:ℝ) < d := by exact_mod_cast hd
  rw [inner_scale hd hx,Real.sqrt_eq_rpow,←Real.rpow_mul hx.le]
  have he : eta d (2*p)*(1/2) + 1 = eta d p + 1/2 := by unfold eta; ring
  rw [←he,Real.rpow_add hx,Real.rpow_one]

theorem field_torus (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L)
    (hp : 0 ≤ p) (hp' : p < d) (hs : (d:ℝ) < 2*p) (hx : 1 ≤ x)
    (hi : (I.card:ℝ) ≤ x) :
    ‖field (Torus.profile e p) I‖ ≤
      spread d p * (N:ℝ)^(-eta d p) * x^(eta d p+1/2) := by
  have hx' := zero_lt_one.trans_le hx
  have h₁ := inner_pos hp'
  have h₂ := outer_pos hs
  have hr : 1 ≤ x^(1/(d:ℝ)) := Real.one_le_rpow hx (by positivity)
  have hn : (0:ℝ) < N := by rw [site_count_real e]; exact pow_pos (side_pos hL) _
  have hl := lower_pos hd p
  refine (convolution_bound e hd hL hp hp' hs hr hi).trans ?_
  rw [inner_scale hd hx',Real.sqrt_mul h₂.le,mul_assoc (Real.sqrt _),outer_scale hd hx',
    mul_assoc (innerConstant _ _),Real.sqrt_eq_rpow x,←Real.rpow_add hx',
    ←add_mul,spread,Real.rpow_neg hn.le]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mass_scale e hd hL hp)).trans_eq ?_
  ring

theorem profile_torus (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L)
    (hp : 0 ≤ p) (hp' : p < d) (hs : (d:ℝ) < 2*p) (hx : 1 ≤ x) :
    profile (Torus.profile e p) ⌊x⌋₊ ≤
      spread d p * (N:ℝ)^(-eta d p) * x^(eta d p+1/2) := by
  apply profile_le
  intro I hi
  exact field_torus e hd hL hp hp' hs hx
    ((Nat.cast_le.mpr hi).trans (Nat.floor_le (zero_le_one.trans hx)))

theorem gamma_torus (e : Fin N ≃ Point d L) (hd : 0 < d) (hL : 2 ≤ L)
    (hp : 0 ≤ p) (hp' : p < d) (hs : (d:ℝ) < 2*p) (hr : 1 ≤ r)
    (J Jz : ℝ) :
    gamma (residual (Torus.profile e p) Jz - residual (Torus.profile e p) J) r ≤
      (2 * |Jz-J| * spread d p) * (N:ℝ)^(-eta d p) * r^(1+eta d p) := by
  refine (gamma_difference (Torus.regular e hd hL hp hp') J Jz r).trans ?_
  have hh := profile_torus e hd hL hp hp' hs hr
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh (abs_nonneg (Jz-J))) (by norm_num : (0:ℝ) ≤ 2))
    (Real.sqrt_nonneg r)).trans_eq ?_
  have hr' := zero_lt_one.trans_le hr
  rw [Real.sqrt_eq_rpow r,show 1 + eta d p = 1/2 + (eta d p + 1/2) by ring,
    Real.rpow_add hr' (1/2) (eta d p + 1/2)]
  ring

end Squeezing.GraphSpin.Sparse
