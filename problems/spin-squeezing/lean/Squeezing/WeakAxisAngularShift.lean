module

public import Squeezing.WeakAxisAngularCharge

@[expose] public section

/-!
# Removing the rotationally invariant part of the generator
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
variable (π : Fin (r+1) ≃ Fin N)
variable {d : ℝ}

variable (s : Ladders N)
variable {u b' : ℕ}


open Pairs.Filter (weightAt weight_le weight_nn weight_zero weight_step
  window_P outside_step component_norm cutoff)
open GraphDynamics


open Pairs.Filter (window_charge profile_source up_input up_last down_input down_first
  up_charged down_charged)
open ProductEnergy (Charged)
local notation "D₁" => GraphDynamics.shifted N 1
local notation "V₀" => component Z W
local notation "win" => Pairs.Filter.window N


open Pairs.Filter (up down)
local notation "Q₀" => jz N

variable {γ : ℝ}
open Pairs.Filter (window_commute up_bound down_bound)
open GraphCost (ideal)

theorem rotational_sector (hn : 0 < N) (hK : Rotational K) (i j l : ℕ) :
    P N l * (K*shift s i j) * P N l = P N l * (shift s i j*K) * P N l := by
  by_cases ho : (i < l ∨ N-l < i) ∨ (j < l ∨ N-l < j)
  · have hz : P N l * shift s i j = 0 := by
      rcases ho with ho|ho
      · rw [Angle.shift,←mul_assoc,(s.commutes i l).eq,←mapTo,outside s ho,zero_mul]
      rw [Angle.shift,←mul_assoc,(s.commutes i l).eq,mul_assoc,
        ←P_star N l,←star_mul,←mapTo,outside s ho,show star (0:Op N) = 0 from map_zero (ContinuousLinearMap.adjoint (𝕜:=ℂ)),mul_zero]
    rw [←mul_assoc,(P_commute l (rotational_commute hK)).eq,mul_assoc K (P N l) (shift s i j),hz,
      ←mul_assoc (P N l),hz,zero_mul,mul_zero]
  rw [←read_left s hK.z.symm,←read_right s hK.z.symm,
    all_rotational s hK hn (by omega : l ≤ i) (by omega : i ≤ N-l),
    all_rotational s hK hn (by omega : l ≤ j) (by omega : j ≤ N-l)]

theorem rotational_shift (hn : 0 < N) (hK : Rotational K) (i j : ℕ) :
    Commute K (shift s i j) := by
  change K * shift s i j = shift s i j * K
  rw [←one_mul (K*_ : Op N),←one_mul (shift s i j*K),←P_sum,sum_mul,sum_mul]
  apply sum_congr rfl
  intro l _
  have hr (A : Op N) (ha : Commute (P N l) A) : P N l * A * P N l = P N l * A := by
    rw [mul_assoc,←ha.eq,←mul_assoc,P_idem]
  have hk := P_commute l (rotational_commute hK)
  have ht := P_shift s i j l
  rw [←hr _ (hk.mul_right ht),←hr _ (ht.mul_right hk)]
  exact rotational_sector s hn hK i j l

theorem direction.commutes (hn : 0 < N) (hK : Rotational K) (ht : direction s T) :
    Commute K T := by
  have he (i j : ℕ) : Commute K (Pairs.Filter.profile s i j) :=
    (HybridQuench.commute_scalar ((rotational_shift s hn hK i j).mul_right
      (window_commute (rotational_commute hK)).symm).symm _).symm
  rcases ht with rfl|rfl
  · exact Commute.sum_right _ _ _ fun _ _ => he _ _
  exact Commute.sum_right _ _ _ fun _ _ => he _ _

theorem centered_amplitude (hn : 0 < N) (W : Mat N) (hγ : |γ| ≤ 1) :
    amplitude (centered W γ) ≤ 2+rowDefect W γ := by
  have he (i : Fin N) : imbalance (centered W γ) 0 i ≤
      (imbalance W γ i+1/N)/2 := by
    rw [imbalance,centered_row,sub_zero,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl ?_))
      (by norm_num)
    rw [abs_div,Nat.abs_cast]
    exact div_le_div_of_nonneg_right hγ (by positivity)
  have hh := sum_le_sum (s:=univ) (fun i _ => he i)
  have hx : (N:ℝ) ≠ 0 := by positivity
  rw [←sum_div,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one_div,div_self hx] at hh
  change rowDefect (centered W γ) 0 ≤ (rowDefect W γ+1)/2 at hh
  rw [amplitude]
  linarith [defect_nn W γ]

theorem remainder_commutator (hn : 0 < N) (hK : Rotational K) (ht : direction s T)
    (hgen : H = K + (g:ℂ) • V₀) (γ : ℝ) :
    ad (H - ideal N (2*γ*g)) T = ((2*g:ℝ):ℂ) • ad (component Z (centered W γ)) T := by
  have he : H - ideal N (2*γ*g) =
      K + ((2*g:ℝ):ℂ) • component Z (centered W γ) -
        ((g*γ/4:ℝ):ℂ) • (1:Op N) := by
    rw [hgen,centered_energy hn, GraphCost.ideal, show 2*γ*g/(2*N) = g*(γ/N) by ring]
    push_cast
    simp only [div_eq_mul_inv]
    module
  rw [he,ad_eq,ad_eq,sub_mul,add_mul,mul_sub,mul_add,scalar_mul,scalar_mul,
    mul_scalar,mul_scalar,one_mul,mul_one,(direction.commutes s hn hK ht).eq]
  module

end Angular
end Squeezing.WeakAxis
