module

public import Squeezing.WeakAxisPairs

@[expose] public section

/-!
# Weighted averages over the neighbors of a spin

With absolute row and column sums bounded by one, averaging vectors
does not increase their squared norm or their expected number of
reversals.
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


theorem average_sq (c : Fin N → ℝ) (h : ∑ i, |c i| ≤ 1) (u : Fin N → Space N) :
    ‖∑ i, (c i:ℂ) • u i‖^2 ≤ ∑ i, |c i| * ‖u i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  have he : (∑ i, |c i| * ‖u i‖)^2 ≤ (∑ i, |c i|)*∑ i, |c i| * ‖u i‖^2 := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => abs_nonneg _)
      (fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    intro i _
    exact le_of_eq (by ring)
  exact he.trans (mul_le_of_le_one_left (sum_nonneg fun _ _ => by positivity) h)

theorem average_number (c : Fin N → ℝ) (h : ∑ i, |c i| ≤ 1) (u : Fin N → Space N) :
    expval (number N) (∑ i, (c i:ℂ) • u i) ≤ ∑ i, |c i| * expval (number N) (u i) := by
  simp only [number_eval,map_sum,map_smul,mul_sum]
  rw [sum_comm (f := fun i j => |c i| * ‖occ j (u i)‖^2)]
  exact sum_le_sum fun j _ => average_sq c h (fun i => occ j (u i))

theorem indicator_star (W : Mat N) (j : Fin N) : star (indicator W j) = indicator W j := by
  rw [indicator,star_sum_op]
  refine sum_congr rfl fun i _ => ?_
  rw [star_smul _ (occ i),Complex.star_def,Complex.conj_ofReal,occ_star]

theorem indicator_commute (W : Mat N) (i j : Fin N) :
    Commute (indicator W i) (indicator W j) :=
  Commute.sum_left _ _ _ fun k _ => Commute.sum_right _ _ _ fun l _ =>
    commute_scales (occ_commute k l) _ _

theorem indicator_total (hw : Regular W) (v : Space N) :
    ∑ j, ‖indicator W j v‖^2 ≤ expval (number N) v := by
  simp only [indicator,sum_apply,smul_apply,number_eval]
  refine (sum_le_sum fun j _ => average_sq _ (hw.cols j) (fun i => occ i v)).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [←sum_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (hw.rows i)

theorem indicator_norm (hw : Regular W) (j : Fin N) (v : Space N) :
    ‖indicator W j v‖ ≤ ‖v‖ := by
  simp only [indicator,sum_apply,smul_apply]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Conditioned.occ_norm i v)
    (abs_nonneg (W i j))).trans ?_
  rw [←sum_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw.cols j)

end Pairs
end Squeezing.WeakAxis
