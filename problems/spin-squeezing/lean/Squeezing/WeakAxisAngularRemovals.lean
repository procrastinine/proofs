module

public import Squeezing.WeakAxisAngularTop
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# The first two commutators with the raising operator
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {g c h t a : ℝ} {v w : Space N}

namespace Angular
open Pairs GraphSpin GraphSpin.Angle GraphEnergy.Sharp
open GibbsSymmetry (mul_scalar scalar_mul)
open GraphEnergy.Gaussian.Balance (site_next site_injective)
open GraphEnergy.Gaussian.Balance.Packet
  (C C_commute C_star C_idem C_charge P_star P_C Ladders ladders)
local notation "chargeAt" => GraphEnergy.Gaussian.Balance.site
variable {W : Mat N} {i j k l r : ℕ} {H T K : Op N} {q : ℝ}

open RotationSpectrum.Magnet (star_norm)
open ProductEnergy.Collective (quarter)
open Radius (occ occ_star occ_eval occ_sq occ_nn occ_commute number number_eval number_nn move)
local notation "rise" => ProductEnergy.raising
variable {γ : ℝ}

def twice (W : Mat N) := ∑ i, ∑ j, (W i j:ℂ) • (plus i * plus j)
def extra (W : Mat N) (γ : ℝ) :=
  ∑ j, (((∑ i, W j i) - γ : ℝ):ℂ) • plus j

theorem plus_sum (N : ℕ) : ∑ i : Fin N, plus i = rise N := by
  rw [ProductEnergy.raising,x_halfSpin,show jy N = halfSpin N Y from y_halfSpin _,Radius.site_sum,Radius.site_sum]
  simp only [plus,sum_add_distrib,smul_sum]

theorem plus_norm (i : Fin N) (v : Space N) : ‖plus i v‖ ≤ ‖v‖ := by
  rw [←quarter_norm (plus i v),←mul_apply_eq_comp,quarter_plus,neg_apply,
    mul_apply_eq_comp,norm_neg,erase_norm]
  exact (Conditioned.occ_norm i _).trans_eq (quarter_norm v)

theorem plus_sq (hv : jz N v = (spin N l:ℂ) • v) :
    ∑ i, ‖plus i v‖^2 = l*‖v‖^2 := by
  have he (i : Fin N) : ‖plus i v‖ = ‖occ i (quarter N v)‖ := by
    rw [←quarter_norm (plus i v),←mul_apply_eq_comp,quarter_plus,neg_apply,
      mul_apply_eq_comp,norm_neg,erase_norm]
  simp_rw [he]
  rw [←number_eval,expval,quarter_sector (ℓ:=(l:ℝ)) hv,inner_smul_right,Complex.re_ofReal_mul,
    Ward.norm_square,quarter_norm]

theorem twice_sq (hw : Regular W) (hv : jz N v = (spin N l:ℂ) • v) :
    ‖twice W v‖^2 ≤ N*l*‖v‖^2 := by
  have he : ‖twice W v‖ ≤ ∑ j, ‖plus j v‖ := by
    simp only [twice,sum_apply,smul_apply,mul_apply_eq_comp]
    rw [sum_comm]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (b:=∑ i, |W i j| * ‖plus j v‖) (sum_le_sum fun i _ => ?_) ?_
    · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (plus_norm i _) (abs_nonneg _)
    rw [←sum_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw.cols _)
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  have hs := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun j => ‖plus j v‖)
  rw [card_univ,Fintype.card_fin,plus_sq hv,←mul_assoc] at hs
  exact hs

theorem extra_norm (W : Mat N) (γ : ℝ) :
    ‖extra W γ‖ ≤ rowDefect W γ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  exact (plus j).opNorm_le_bound zero_le_one fun v => (plus_norm j v).trans_eq (one_mul _).symm

theorem rise_z (i : Fin N) : ad (rise N) (site Z i) = -plus i := by
  rw [ProductEnergy.raising,ad_eq,add_mul,mul_add,scalar_mul,mul_scalar,
    show jx N * site Z i + I • (jy N * site Z i) -
        (site Z i * jx N + I • (site Z i * jy N)) =
      jx N * site Z i - site Z i * jx N + I • (jy N * site Z i - site Z i * jy N) by module,
    (site_relations i).xz,(site_relations i).yz,smul_smul,Complex.I_mul_I,plus]
  module

theorem rise_plus (i : Fin N) : ad (rise N) (plus i) = 0 := by
  have ha : ad (rise N) (site X i) = I • (-(I • site Z i)) := by
    rw [ProductEnergy.raising,ad_eq,add_mul,mul_add,scalar_mul,mul_scalar]
    have he : jx N * site X i = site X i * jx N := sub_eq_zero.mp (site_relations i).xx
    rw [he,←(site_relations i).yx]
    module
  have hb : ad (rise N) (site Y i) = I • site Z i := by
    rw [ProductEnergy.raising,ad_eq,add_mul,mul_add,scalar_mul,mul_scalar]
    have he : jy N * site Y i = site Y i * jy N := sub_eq_zero.mp (site_relations i).yy
    rw [he,←(site_relations i).xy]
    module
  rw [plus,map_add,map_smul,ha,hb]
  module

theorem double_rise (W : Mat N) :
    ad (rise N) (ad (rise N) (component Z W)) = (2:ℂ) • twice W := by
  simp only [component,map_sum,map_smul,ad_mul,rise_z,map_add,map_neg,rise_plus,
    twice,smul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [neg_zero,zero_mul,mul_zero,neg_mul_neg (plus i) (plus j)]
  module


theorem plus_away {i j : Fin N} (h : i ≠ j) : Commute (site Z i) (plus j) :=
  (sites_commute Z X h).add_right (commute_scale (sites_commute Z Y h) _)

theorem rise_current (hw : Regular W) (hs : W.IsSymm) (γ : ℝ) :
    ad (rise N) (component Z W) =
      (2:ℂ) • removeZ W - extra W γ - (γ:ℂ) • rise N := by
  have hm (i j : Fin N) :
      (W j i:ℂ) • (-plus j * site Z i) = (W i j:ℂ) • (site Z i * -plus j) := by
    by_cases h : i=j
    · subst i
      simp only [hw.hollow,Complex.ofReal_zero]
      module
    rw [hs.apply i j,neg_mul (plus j) (site Z i),mul_neg (site Z i) (plus j),(plus_away h).eq]
  have hf : ad (rise N) (component Z W) =
      ∑ i, ∑ j, (2:ℂ) • (W i j:ℂ) • (site Z i * -plus j) := by
    simp only [component,map_sum,map_smul,ad_mul,rise_z,smul_add,sum_add_distrib]
    rw [sum_comm (f:=fun i j => (W i j:ℂ) • (-plus i * site Z j))]
    simp only [hm,←sum_add_distrib]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    module
  have hsum (j : Fin N) : ∑ i, W j i = ∑ i, W i j := sum_congr rfl fun i _ => hs.apply i j
  have hc : extra W γ + (γ:ℂ) • rise N = ∑ i, ∑ j, (W i j:ℂ) • plus j := by
    rw [extra,←plus_sum,smul_sum,←sum_add_distrib,sum_comm (f:=fun i j => (W i j:ℂ) • plus j)]
    apply sum_congr rfl
    intro j _
    rw [←sum_smul,←Complex.ofReal_sum,←hsum j]
    push_cast
    module
  rw [hf,sub_sub,hc,removeZ]
  simp only [smul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Pairs.down,sub_mul,scalar_mul,one_mul,mul_neg (site Z i) (plus j)]
  push_cast
  module

end Angular
end Squeezing.WeakAxis
