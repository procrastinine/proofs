module

public import Squeezing.GraphSpinAngleShift
public import Squeezing.GraphSpinAngleResolution
public import Squeezing.WeakAxisPairsChargeSector
public import Squeezing.WeakAxisPairsRows

@[expose] public section

/-!
# Axial and isotropic energies at the highest weight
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


def aligned (W : Mat N) : ℝ := ∑ i, ∑ j, W i j / 4

def reversedMass (v : Space N) (i : Fin N) : ℝ :=
  ∑ x : Config N, GraphSpin.down i x * ‖v x‖^2

theorem reversed_nn (v : Space N) (i : Fin N) : 0 ≤ reversedMass v i :=
  sum_nonneg fun _ _ => mul_nonneg (by unfold GraphSpin.down; split <;> norm_num) (sq_nonneg _)

theorem reversed_total (hv : jz N v = (q:ℂ) • v) :
    ∑ i, reversedMass v i = ((N:ℝ)/2-q)*‖v‖^2 := by
  simp only [reversedMass]
  rw [sum_comm]
  simp_rw [←sum_mul,down_total]
  let f := fun x : ℝ => (N:ℝ)/2-x
  rw [←profile_form f,expval,Axial.profile_eigen f hv,inner_smul_right,Complex.re_ofReal_mul,
    Ward.norm_square]

theorem mass_sum (hw : Regular W) (hv : jz N v = (q:ℂ) • v) :
    (∑ i, ∑ j, |W i j| * (reversedMass v i + reversedMass v j)) ≤
      2*((N:ℝ)/2-q)*‖v‖^2 := by
  simp only [mul_add,sum_add_distrib]
  rw [sum_comm (f:=fun i j => |W i j| * reversedMass v j)]
  have h₁ (i : Fin N) := mul_le_of_le_one_left (reversed_nn v i) (hw.rows i)
  have h₂ (j : Fin N) := mul_le_of_le_one_left (reversed_nn v j) (hw.cols j)
  simp only [←sum_mul]
  refine (add_le_add (sum_le_sum fun i _ => h₁ i) (sum_le_sum fun j _ => h₂ j)).trans_eq ?_
  rw [reversed_total hv]
  ring

theorem aligned_le (hw : Regular W) : |aligned W| ≤ N/4 := by
  rw [aligned]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h (i : Fin N) : |∑ j, W i j / 4| ≤ 1/4 := by
    rw [←sum_div,abs_div,abs_of_pos (show (0:ℝ)<4 by norm_num)]
    exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans (hw.rows i)) (by norm_num)
  refine (sum_le_sum fun i _ => h i).trans_eq ?_
  simp
  ring

theorem zz_near (v : Space N) (i j : Fin N) :
    |correlation v i j - 1/4 * ‖v‖^2| ≤ reversedMass v i + reversedMass v j := by
  have h (x : Config N) :
      |Sparse.axial x i * Sparse.axial x j - 1/4| ≤ GraphSpin.down i x + GraphSpin.down j x := by
    cases h₁ : x i <;> cases h₂ : x j <;> norm_num [Sparse.axial,GraphSpin.down,h₁,h₂]
  rw [correlation,expval,PiLp.inner_apply,Complex.re_sum,EuclideanSpace.norm_sq_eq,
    mul_sum,←sum_sub_distrib,reversedMass,reversedMass,←sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [mul_apply_eq_comp,Sparse.site_apply,Sparse.site_apply,←mul_assoc,←Complex.ofReal_mul,
    ←smul_eq_mul,inner_smul_right,Complex.re_ofReal_mul,
    show (⟪v x,v x⟫_ℂ).re = ‖v x‖^2 from (@norm_sq_eq_re_inner ℂ ℂ _ _ _ (v x)).symm,
    ←sub_mul,abs_mul,abs_of_nonneg (sq_nonneg (‖v x‖)),←add_mul]
  exact mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)

theorem singlet_near (v : Space N) (i j : Fin N) :
    Radius.separation v i j^2 ≤ reversedMass v i + reversedMass v j := by
  rw [Radius.separation,←singlet_form,reversedMass,reversedMass,←sum_add_distrib]
  simpa only [add_mul] using singlet_down i j v

theorem axial_top (hw : Regular W) (hv : jz N v = (q:ℂ) • v) :
    |expval (component Z W) v - aligned W * ‖v‖^2| ≤ 2*((N:ℝ)/2-q)*‖v‖^2 := by
  simp only [Pairs.row_sum,bondRow,aligned,sum_mul,←sum_sub_distrib]
  refine le_trans ?_ (mass_sum hw hv)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [show W i j/4 * ‖v‖^2 = W i j * (1/4*‖v‖^2) by ring,←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (zz_near v i j) (abs_nonneg _)

theorem isotropic_top (hw : Regular W) (hv : jz N v = (q:ℂ) • v) :
    |expval (V W W W) v - aligned W * ‖v‖^2| ≤ 2*((N:ℝ)/2-q)*‖v‖^2 := by
  rw [V,form_add,form_add]
  simp only [component,eval_sum,expval_rsmul,aligned,sum_mul,←sum_add_distrib,←sum_sub_distrib]
  refine le_trans ?_ (mass_sum hw hv)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  by_cases hij : i=j
  · subst j
    simp [hw.hollow]
  have he := Radius.separation_dot v i j
  rw [ite_eq_right hij,add_zero] at he
  rw [←mul_add,←mul_add,show W i j/4 * ‖v‖^2 = W i j * (1/4*‖v‖^2) by ring,←mul_sub,
    abs_mul,abs_sub_comm,←he,abs_of_nonneg (sq_nonneg (Radius.separation v i j))]
  exact mul_le_mul_of_nonneg_left (singlet_near v i j) (abs_nonneg _)

end Angular
end Squeezing.WeakAxis
