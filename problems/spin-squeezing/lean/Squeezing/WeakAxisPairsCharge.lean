module

public import Squeezing.WeakAxisPairsPhysical
public import Squeezing.WeakAxisPairsPath
public import Squeezing.ProductEnergyCollectiveTilt

@[expose] public section

/-!
# The same pair observables in the charge basis

A quarter turn about y sends a down spin in the charge basis to a
reversal in the polarized basis. It preserves every singlet projector.
The spin raising matrix acquires only a minus sign.
-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {b : ℕ} {g a h : ℝ} {v w : Space N}

namespace Pairs
open Radius (occ occ_star occ_eval occ_sq occ_nn occ_commute number number_eval number_nn move)
open GibbsSymmetry (mul_scalar scalar_mul)
variable {W : Mat N} {i j k l : Fin N} {ℓ : ℝ}


open ProductEnergy.Collective (quarter quarter_unitary quarter_commute quarter_x)
open Velocity


def down (i : Fin N) := ((1/2:ℝ):ℂ) • (1:Op N) - site Z i

def plus (i : Fin N) := site X i + I • site Y i

def closeZ (W : Mat N) := ∑ i, ∑ j, ((|W i j|:ℝ):ℂ) • (down i * down j)

def removeZ (W : Mat N) := ∑ i, ∑ j, (W i j:ℂ) • (down i * plus j)

theorem quarter_form (N : ℕ) : quarter N = expo (jy N) AuxiliaryBlock.quarter := by
  unfold quarter propagator expo AuxiliaryBlock.quarter
  congr 2
  push_cast
  ring

theorem quarter_z (i : Fin N) :
    quarter N * site Z i = site X i * quarter N := by
  rw [quarter_form]
  refine (AuxiliaryBlock.quarter_turn ?_ (site_relations i).yz).symm
  rw [←neg_sub,(site_relations i).yx,neg_neg]

theorem quarter_lateral (i : Fin N) :
    quarter N * site X i = -site Z i * quarter N := by
  rw [quarter_form]
  refine (AuxiliaryBlock.quarter_turn ?_ ?_).symm
  · rw [neg_mul (site Z i) (jy N),mul_neg (jy N) (site Z i)]
    rw [← (site_relations i).yz]
    abel
  rw [(site_relations i).yx,smul_neg]

theorem quarter_y (i : Fin N) :
    quarter N * site Y i = site Y i * quarter N :=
  (propagator_commutes (show Commute (jy N) (site Y i) from
    sub_eq_zero.mp (site_relations i).yy) (Real.pi/2)).eq

theorem quarter_down (i : Fin N) :
    quarter N * down i = occ i * quarter N := by
  rw [down,occ,mul_sub,sub_mul,mul_scalar,scalar_mul,one_mul,mul_one,quarter_z]

theorem quarter_plus (i : Fin N) :
    quarter N * plus i = -(erase i * quarter N) := by
  have hh : -site Z i + I • site Y i = -erase i := by
    have he := congrArg (fun A : Op N => I • A) (raising i)
    simp only [smul_add,smul_smul,Complex.I_mul_I] at he
    rw [show -site Z i + I • site Y i = I • site Y i + (-1:ℂ) • site Z i by module,
      he]
    module
  rw [plus,mul_add,mul_scalar,quarter_lateral,quarter_y,←scalar_mul,←add_mul,hh,neg_mul (erase i) (quarter N)]

theorem quarter_close (W : Mat N) :
    quarter N * closeZ W = close W * quarter N := by
  simp only [closeZ,close,mul_sum,sum_mul,mul_scalar,scalar_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [←mul_assoc,quarter_down,mul_assoc,quarter_down,←mul_assoc]

theorem quarter_remove (W : Mat N) :
    quarter N * removeZ W = -remove W * quarter N := by
  rw [neg_mul (remove W) (quarter N)]
  simp only [removeZ,remove,mul_sum,sum_mul,mul_scalar,scalar_mul,←sum_neg_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [←mul_assoc,quarter_down,mul_assoc,quarter_plus,mul_neg (occ i) (erase j * quarter N),smul_neg,←mul_assoc]

end Pairs
end Squeezing.WeakAxis
