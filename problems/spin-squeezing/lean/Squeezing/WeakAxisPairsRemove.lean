module

public import Squeezing.WeakAxisPairsAverage

@[expose] public section

/-!
# The cost of removing a reversal

The conditioning site remains occupied after the removal. Its support
projection allows the sum over sites to be estimated by the number of
reversals remaining in the output.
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


theorem remove_edge (i j : Fin N) :
    star (erase j * occ i) * (number N * (erase j * occ i)) =
      (number N-1)*(occ i*occ j) := by
  have hc (k : Fin N) : Commute (occ k) (number N-1) :=
    (ncomm k).symm.sub_right (Commute.one_right _)
  rw [star_mul (erase j) (occ i),occ_star,←mul_assoc (number N),count_change,
    mul_assoc (occ i),←mul_assoc (star (erase j)),←mul_assoc (star (erase j)),erase_id,
    (hc j).eq,mul_assoc (number N-1),(occ_commute j i).eq,←mul_assoc (occ i) (number N-1),
    (hc i).eq,mul_assoc,←mul_assoc (occ i),occ_sq]

theorem remove_eval (h : i ≠ j) (v : Space N) :
    expval (number N) (occ i (erase j v)) =
      expval ((number N-1)*(occ i*occ j)) v := by
  rw [←mul_apply_eq_comp,(commute_off h).eq,←remove_edge,expval,expval]
  conv_rhs =>
    rw [mul_apply_eq_comp,ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem remove_bound (hw : Regular W) (v : Space N) :
    ‖remove W v‖^2 ≤ expval ((number N-1)*close W) v := by
  let u := fun i => ∑ j, (W i j:ℂ) • occ i (erase j v)
  have hu (i : Fin N) : occ i (u i) = u i := by
    unfold u
    simp only [map_sum,map_smul]
    apply sum_congr rfl
    intro j _
    rw [←mul_apply_eq_comp,occ_sq]
  have he : remove W v = ∑ i, u i := by
    simp only [remove,sum_apply,smul_apply,mul_apply_eq_comp,u]
  rw [he]
  refine (Conditioned.sum_sq u hu).trans ?_
  simp only [close,mul_sum,mul_scalar,eval_sum,expval_rsmul]
  apply sum_le_sum
  intro i _
  refine (average_number _ (hw.rows i) (fun j => occ i (erase j v))).trans ?_
  apply sum_le_sum
  intro j _
  by_cases hij : i = j
  · subst i
    simp [hw.hollow]
  rw [remove_eval hij]

theorem close_nn (W : Mat N) (v : Space N) : 0 ≤ expval (close W) v := by
  simp only [close,eval_sum,expval_rsmul]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (abs_nonneg _) (Radius.occ_positive _ _ _)

theorem remove_sector (hw : Regular W) (hv : number N v = (ℓ:ℂ) • v) :
    ‖remove W v‖^2 ≤ (ℓ-1)*expval (close W) v := by
  refine (remove_bound hw v).trans_eq ?_
  rw [sub_mul,one_mul,eval_sub,expval,mul_apply_eq_comp,move (Radius.number_star N),
    hv,inner_smul_left,Complex.conj_ofReal,Complex.re_ofReal_mul,expval]
  ring

end Pairs
end Squeezing.WeakAxis
