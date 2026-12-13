module

public import Squeezing.WeakAxisPairsAverage

@[expose] public section

/-!
# Commuting the removal and its adjoint

Group the terms by the spin that changes. The contribution of every
pair of distinct changing sites then has exactly two terms. Their
coefficients are the two orientations of the bond between these sites.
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


def piece (W : Mat N) (i : Fin N) := indicator W i * erase i

theorem remove_sum (W : Mat N) : remove W = ∑ i, piece W i := by
  simp only [remove,piece,indicator,sum_mul,scalar_mul]
  rw [sum_comm]

theorem piece_star (W : Mat N) (i : Fin N) :
    star (piece W i) = star (erase i) * indicator W i := by
  rw [piece,star_mul (indicator W i),indicator_star]

theorem erase_indicator (W : Mat N) (i j : Fin N) :
    erase i * indicator W j =
      indicator W j * erase i + (W i j:ℂ) • erase i := by
  have he (k : Fin N) :
      (W k j:ℂ) • (erase i*occ k - occ k*erase i) =
      if k=i then (W i j:ℂ) • erase i else 0 := by
    by_cases hk : k = i
    · subst k
      rw [input,output,sub_zero,ite_eq_left rfl]
    rw [ite_eq_right hk,(commute_off hk).eq,sub_self]
    module
  rw [←sub_eq_iff_eq_add']
  simp only [indicator,mul_sum,sum_mul,mul_scalar,scalar_mul,←sum_sub_distrib]
  rw [show (W i j:ℂ) • erase i =
      ∑ k, if k=i then (W i j:ℂ) • erase i else 0 by simp]
  apply sum_congr rfl
  intro k _
  rw [←smul_sub (W k j:ℂ) (erase i * occ k),he]

theorem indicator_create (W : Mat N) (i j : Fin N) :
    indicator W j * star (erase i) =
      star (erase i) * indicator W j + (W i j:ℂ) • star (erase i) := by
  have he := congrArg star (erase_indicator W i j)
  rw [star_mul (erase i),star_add _ ((W i j:ℂ) • erase i),star_mul (indicator W j),
    star_smul _ (erase i),Complex.star_def,Complex.conj_ofReal,indicator_star] at he
  exact he

theorem reorder (W : Mat N) (h : i ≠ j) :
    piece W i * star (piece W j) =
      star (piece W j) * piece W i +
      ((W j i:ℂ) • (star (erase j) * (erase i * indicator W j)) +
       (W i j:ℂ) • (star (erase j) * (indicator W i * erase i))) := by
  have hp : piece W i * star (piece W j) =
      (indicator W i * star (erase j)) * (erase i * indicator W j) := by
    rw [piece_star,piece,mul_assoc,←mul_assoc (erase i),(disjoint h).eq]
    simp only [mul_assoc]
  rw [hp,indicator_create,add_mul]
  have ha : star (erase j) * indicator W i * (erase i * indicator W j) =
      star (piece W j) * piece W i +
       (W i j:ℂ) • (star (erase j) * (indicator W i * erase i)) := by
    rw [erase_indicator,mul_add,←mul_assoc _ (indicator W j),piece_star,piece]
    simp only [mul_scalar,mul_assoc]
    rw [←mul_assoc (indicator W i),(indicator_commute W i j).eq,mul_assoc]
  rw [ha,scalar_mul]
  abel

end Pairs
end Squeezing.WeakAxis
