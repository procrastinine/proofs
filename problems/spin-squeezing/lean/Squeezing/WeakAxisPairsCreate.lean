module

public import Squeezing.WeakAxisPairsCrossBound
public import Squeezing.WeakAxisPairsRemove

@[expose] public section

/-!
# A uniform estimate for adding a reversal

For arbitrary real signed weights with bounded incident strength, the
increase in squared norm from removal to addition is at most three
times the expected number of reversed spins.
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


theorem correction_total (hw : Regular W) (v : Space N) :
    ∑ i, ∑ j, correction W v i j ≤ 2*expval (number N) v := by
  let c := fun i j => (|W j i| + |W i j|)*‖occ i v‖^2
  have he (i j) : correction W v i j = (c i j + c j i)/2 := by
    unfold correction c
    ring
  simp only [he,←sum_div,sum_add_distrib]
  rw [sum_comm (f := fun i j => c j i),add_self_div_two,number_eval,mul_sum]
  apply sum_le_sum
  intro i _
  unfold c
  rw [←sum_mul,sum_add_distrib]
  exact mul_le_mul_of_nonneg_right (by linarith only [hw.rows i,hw.cols i]) (sq_nonneg _)

theorem create_bound_total (hw : Regular W) (v : Space N) :
    ‖star (remove W) v‖^2 ≤ ‖remove W v‖^2 + 3 * expval (number N) v := by
  have he := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => cross_bound hw v i j
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true] at he
  rw [sum_comm (f := fun i j => expval (star (piece W j)*piece W i) v)] at he
  rw [←norm_form,star_star,←norm_form (remove W),remove_sum,star_sum_op]
  simp only [sum_mul,mul_sum,eval_sum]
  rw [sum_comm,sum_comm (f := fun i j => expval (star (piece W j)*piece W i) v)]
  linarith only [he,correction_total hw v,indicator_total hw v]

theorem create_sector (hw : Regular W) (hv : number N v = (ℓ:ℂ) • v) :
    ‖star (remove W) v‖^2 ≤ (ℓ-1)*expval (close W) v + 3*ℓ*‖v‖^2 := by
  have ht : expval (number N) v = ℓ*‖v‖^2 := by
    rw [expval,hv,inner_smul_right,Complex.re_ofReal_mul,Ward.norm_square]
  linarith only [create_bound_total hw v,remove_sector hw hv,ht]

end Pairs
end Squeezing.WeakAxis
