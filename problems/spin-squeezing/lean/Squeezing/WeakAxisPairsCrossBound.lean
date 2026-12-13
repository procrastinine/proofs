module

public import Squeezing.WeakAxisPairsCross

@[expose] public section

/-!
# Estimating the commutator between two changing sites

A single oriented correction is bounded by the average of the two
occupation probabilities, times the absolute bond strength. The
diagonal contribution is bounded by the squared conditioning field.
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


theorem erase_norm (i : Fin N) (v : Space N) : ‖erase i v‖ = ‖occ i v‖ := by
  rw [←sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),erase_sq,occ_eval]

theorem indicator_occ (W : Mat N) (i j : Fin N) : Commute (occ i) (indicator W j) :=
  Commute.sum_right _ _ _ fun k _ => commute_scale (occ_commute i k) _

theorem erase_indicator_norm (hw : Regular W) (i j : Fin N) (v : Space N) :
    ‖erase i (indicator W j v)‖ ≤ ‖occ i v‖ := by
  rw [erase_norm,←mul_apply_eq_comp,(indicator_occ W i j).eq,mul_apply_eq_comp]
  exact indicator_norm hw _ _

theorem paid {T : Op N} (h : ‖T v‖ ≤ ‖occ i v‖) (j : Fin N) (c : ℝ) :
    c * expval (star (erase j) * T) v ≤
      |c| * ((‖occ i v‖^2 + ‖occ j v‖^2)/2) := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul,expval,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hh := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ) (erase j v) (T v))
  rw [erase_norm] at hh
  linarith only [hh,mul_le_mul_of_nonneg_left h (norm_nonneg (occ j v)),
    sq_nonneg (‖occ i v‖-‖occ j v‖)]

def correction (W : Mat N) (v : Space N) (i j : Fin N) :=
  (|W j i| + |W i j|) * ((‖occ i v‖^2+‖occ j v‖^2)/2)

theorem across (hw : Regular W) (v : Space N) (h : i ≠ j) :
    expval (piece W i * star (piece W j)) v ≤
      expval (star (piece W j) * piece W i) v + correction W v i j := by
  rw [reorder W h,form_add,form_add,expval_rsmul,expval_rsmul,correction,add_mul]
  apply add_le_add le_rfl
  apply add_le_add
  · exact paid (T := erase i * indicator W j) (erase_indicator_norm hw i j v) j (W j i)
  exact paid (T := indicator W i * erase i)
    ((indicator_norm hw i (erase i v)).trans_eq (erase_norm i v)) j (W i j)

theorem norm_form (A : Op N) (v : Space N) :
    expval (star A * A) v = ‖A v‖^2 := by
  rw [expval,mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm

theorem onsite (W : Mat N) (v : Space N) (i : Fin N) :
    expval (piece W i * star (piece W i)) v ≤ ‖indicator W i v‖^2 := by
  have he := norm_form (star (piece W i)) v
  rw [star_star] at he
  rw [he,piece_star,mul_apply_eq_comp]
  exact pow_le_pow_left₀ (norm_nonneg _) (create_bound _ _) 2

theorem cross_bound (hw : Regular W) (v : Space N) (i j : Fin N) :
    expval (piece W i * star (piece W j)) v ≤
      expval (star (piece W j) * piece W i) v + correction W v i j +
        if i=j then ‖indicator W i v‖^2 else 0 := by
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl,norm_form]
    exact (onsite W v i).trans (le_add_of_nonneg_left (by unfold correction; positivity))
  rw [ite_eq_right h,add_zero]
  exact across hw v h

end Pairs
end Squeezing.WeakAxis
