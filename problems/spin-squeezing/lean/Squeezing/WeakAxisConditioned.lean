module

public import Squeezing.WeakAxisForms

@[expose] public section

/-!
# A sum of vectors supported on reversed spins

If uᵢ is supported on reversal i, its overlap with uⱼ can be
computed after projecting both onto the intersection. The sum of the
squared norms of the resulting projections counts the reversals.

-/

noncomputable section
namespace Squeezing.WeakAxis
open Finset ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture GraphEnergy Mixed QuarticThermal
open scoped ComplexConjugate InnerProductSpace
open Complex (I)
variable {N : ℕ} {b : ℕ} {g a h : ℝ} {v w : Space N}

namespace Conditioned
open Radius (occ occ_star occ_eval occ_sq occ_nn number number_eval move)


theorem exchange_inner {i j : Fin N} (hi : occ i v = v) (hj : occ j w = w) :
    ⟪v,w⟫_ℂ = ⟪occ j v,occ i w⟫_ℂ := by
  rw [←move (occ_star j),←mul_apply_eq_comp,(Radius.occ_commute j i).eq,
    mul_apply_eq_comp,hj,move (occ_star i),hi]

theorem pair_le {i j : Fin N} (hi : occ i v = v) (hj : occ j w = w) :
    2*(⟪v,w⟫_ℂ).re ≤ ‖occ j v‖^2 + ‖occ i w‖^2 := by
  have hh := sq_nonneg ‖occ j v - occ i w‖
  rw [norm_sub_sq (𝕜:=ℂ),RCLike.re_to_complex,←exchange_inner hi hj] at hh
  linarith only [hh]

theorem sum_sq (u : Fin N → Space N) (hu : ∀ i, occ i (u i) = u i) :
    ‖∑ i, u i‖^2 ≤ ∑ i, expval (number N) (u i) := by
  have hh := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => pair_le (hu i) (hu j)
  simp only [←mul_sum,sum_add_distrib] at hh
  have he : (∑ i, ∑ j, ‖occ i (u j)‖^2) = ∑ i, ∑ j, ‖occ j (u i)‖^2 := sum_comm
  rw [he] at hh
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),RCLike.re_to_complex]
  simp only [sum_inner,inner_sum,Complex.re_sum,number_eval]
  rw [sum_comm]
  linarith only [hh]

theorem occ_norm (i : Fin N) (v : Space N) : ‖occ i v‖ ≤ ‖v‖ := by
  have he := Radius.eval_le_norm (occ i) v
  rw [occ_eval] at he
  nlinarith only [he,norm_nonneg (occ i v),norm_nonneg v]

theorem z_sq (i : Fin N) (v : Space N) : ‖site Z i v‖^2 = 1/4*‖v‖^2 := by
  rw [←Clipped.Path.field_z i,Clipped.Path.field_norm_sq (by norm_num : (0:ℝ)^2+1^2=1)]

theorem commute {i j : Fin N} (h : i ≠ j) : Commute (occ i) (site Z j) :=
  (commute_scale (Commute.one_right _) _).symm.sub_left (sites_commute X Z h)

theorem after_flip (i j : Fin N) (v : Space N) :
    ‖occ i (site Z j v)‖^2 ≤ 1/4*‖occ i v‖^2 + if i=j then 1/4*‖v‖^2 else 0 := by
  by_cases he : i = j
  · rw [ite_eq_left he]
    exact (pow_le_pow_left₀ (norm_nonneg _) (occ_norm i _) 2).trans
      ((z_sq _ _).le.trans (le_add_of_nonneg_left (by positivity)))
  rw [←mul_apply_eq_comp,(commute he).eq,mul_apply_eq_comp,z_sq,ite_eq_right he,add_zero]

theorem number_flip (j : Fin N) (v : Space N) :
    expval (number N) (site Z j v) ≤ 1/4*expval (count N) v := by
  rw [number_eval]
  refine (sum_le_sum (s := univ) fun i _ => after_flip i j v).trans ?_
  rw [sum_add_distrib,←mul_sum,sum_ite_eq',ite_eq_left (mem_univ _),count_eval,number_eval]
  linarith


theorem weighted_count (v : Space N) :
    ∑ i, expval (count N) (occ i v) ≤ ‖count N v‖^2 := by
  have hh := Radius.weighted_M 1 v
  rw [Radius.weighted,one_mul,Radius.average] at hh
  simp only [Radius.count_id] at hh
  have hn : 0 ≤ expval (count N) v := (sq_nonneg _).trans (count_nn v)
  change expval (count N) v + (∑ i, expval (count N) (occ i v)) = ‖count N v‖^2 at hh
  exact (le_add_of_nonneg_left hn).trans_eq hh

theorem controlled (f : Fin N → Fin N) (hf : ∀ i, i ≠ f i) (v : Space N) :
    ‖∑ i, site Z (f i) (occ i v)‖ ≤ 1/2 * ‖count N v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have hu (i : Fin N) : occ i (site Z (f i) (occ i v)) = site Z (f i) (occ i v) := by
    have hh : occ i (occ i v) = occ i v := by rw [←mul_apply_eq_comp,occ_sq]
    rw [←mul_apply_eq_comp,(commute (hf i)).eq,mul_apply_eq_comp,hh]
  refine (sum_sq _ hu).trans ((sum_le_sum fun i _ => number_flip (f i) (occ i v)).trans ?_)
  rw [←mul_sum]
  linarith only [weighted_count v]

end Conditioned
end Squeezing.WeakAxis
