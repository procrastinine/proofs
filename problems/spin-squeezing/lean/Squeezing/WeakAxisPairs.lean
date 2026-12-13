module

public import Squeezing.WeakAxisConditioned

@[expose] public section

/-!
# An axial spin conditioned on another spin having reversed

An oriented interaction supplies the conditioning site first and the
site that changes second. Its weights can have either sign. The absolute
row and column sums bound the strength incident in each orientation.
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


structure Regular (W : Mat N) : Prop where
  hollow : ∀ i, W i i = 0
  rows : ∀ i, ∑ j, |W i j| ≤ 1
  cols : ∀ j, ∑ i, |W i j| ≤ 1

/-- Remove one reversal, with unit amplitude on the occupied state. -/
def erase (j : Fin N) := (2:ℂ) • (site Z j * occ j)

/-- Count occupied pairs with the absolute values of the prescribed weights. -/
def close (W : Mat N) := ∑ i, ∑ j, ((|W i j|:ℝ):ℂ) • (occ i * occ j)

/-- A weighted sum of removals conditional on a reversal at the first site. -/
def remove (W : Mat N) := ∑ i, ∑ j, (W i j:ℂ) • (occ i * erase j)

def indicator (W : Mat N) (j : Fin N) := ∑ i, (W i j:ℂ) • occ i

theorem erase_star (j : Fin N) : star (erase j) = (2:ℂ) • (occ j * site Z j) := by
  rw [erase,star_smul _ (site Z j * occ j),star_mul (site Z j) (occ j),
    z_axis.site_star,occ_star,star_ofNat]

theorem occ_z (j : Fin N) :
    occ j * site Z j + site Z j * occ j = site Z j := by
  simp only [occ,sub_mul,mul_sub,scalar_mul,mul_scalar,one_mul,mul_one]
  have he : site X j * site Z j = -(site Z j * site X j) := by
    simp only [site,mul_scalar,scalar_mul,zx_anti j,smul_neg]
  rw [he]
  push_cast
  module

theorem erase_sum (j : Fin N) : erase j + star (erase j) = (2:ℂ) • site Z j := by
  rw [erase_star,erase,add_comm,←smul_add (2:ℂ) (occ j * site Z j),occ_z]

theorem input (j : Fin N) : erase j * occ j = erase j := by
  rw [erase,scalar_mul,mul_assoc,occ_sq]

theorem output (j : Fin N) : occ j * erase j = 0 := by
  have he := congrArg (· * occ j) (occ_z j)
  rw [add_mul,mul_assoc (site Z j),occ_sq] at he
  have hh : occ j * site Z j * occ j = 0 := by exact add_right_cancel (he.trans (zero_add _).symm)
  rw [erase,mul_scalar,←mul_assoc,hh]
  module

theorem erase_id (j : Fin N) : star (erase j) * erase j = occ j := by
  rw [erase_star,erase,scalar_mul,mul_scalar,mul_assoc (occ j),
    ←mul_assoc (site Z j),z_axis.site_square,scalar_mul,one_mul,mul_scalar,occ_sq]
  module

theorem commute_off (h : i ≠ j) : Commute (occ i) (erase j) :=
  commute_scale ((Conditioned.commute h).mul_right (occ_commute i j)) _

theorem disjoint (h : i ≠ j) : Commute (erase i) (star (erase j)) := by
  rw [erase_star,erase]
  exact commute_scales (((Conditioned.commute h.symm).symm.mul_right (sites_commute Z Z h)).mul_left
    ((occ_commute i j).mul_right (Conditioned.commute h))) _ _

theorem erase_sq (j : Fin N) (v : Space N) : ‖erase j v‖^2 = expval (occ j) v := by
  rw [expval,←erase_id j,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact norm_sq_eq_re_inner (𝕜:=ℂ) _

theorem create_bound (j : Fin N) (v : Space N) : ‖star (erase j) v‖ ≤ ‖v‖ := by
  rw [erase_star,smul_apply,mul_apply_eq_comp,norm_smul,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (Conditioned.occ_norm _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,Conditioned.z_sq]
  linarith only


theorem ncomm (i : Fin N) : Commute (number N) (occ i) :=
  Commute.sum_left _ _ _ fun j _ => occ_commute j i

theorem erase_change (i j : Fin N) :
    occ i * erase j - erase j * occ i = if i=j then -erase j else 0 := by
  by_cases he : i = j
  · subst i
    rw [output,input,zero_sub,ite_eq_left rfl]
  rw [(commute_off he).eq,sub_self,ite_eq_right he]

theorem count_change (j : Fin N) :
    number N * erase j = erase j * (number N-1) := by
  rw [mul_sub,mul_one,sub_eq_add_neg,←sub_eq_iff_eq_add']
  simp only [number,sum_mul,mul_sum,←sum_sub_distrib,erase_change]
  simp

end Pairs
end Squeezing.WeakAxis
