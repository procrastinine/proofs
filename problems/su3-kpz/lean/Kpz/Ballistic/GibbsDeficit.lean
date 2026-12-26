import Kpz.Ballistic.GibbsBlocks

/-!
# Second moment of the distance from the highest weight

When the distance exceeds twice the logarithm of the dimension, half of
the exponential decay compensates for the sum of all multiplicities.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalOrder Kpz.ThermalCurrent.Reduction

namespace Gaps

variable {α : Type} [Fintype α] [DecidableEq α] {H K X : Mat α}
    {J : Type} [Fintype J] (R : Resolution (two H K) J)

def error (m : ℕ) : ℝ := (2 * Real.log m)^2 + 9

lemma error_pos (m : ℕ) : 0 < error m := by unfold error; positivity

private lemma tail {t M : ℝ} (hM : 0 < M) (ht : 2 * Real.log M < t) (hp : 0 ≤ t) :
    t^2 * Real.exp (-t) ≤ 8 / M := by
  have hb : t^2 / Real.exp (t/2) ≤ 8 := by
    rw [div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.quadratic_le_exp_of_nonneg (show 0 ≤ t/2 by positivity)]
  have hc : M ≤ Real.exp (t/2) := by
    rw [← Real.log_le_iff_le_exp hM]
    linarith
  rw [Real.exp_neg,← div_eq_mul_inv]
  calc
    _ = t^2 / Real.exp (t/2) / Real.exp (t/2) := by
      have he := Real.exp_add (t/2) (t/2)
      rw [add_halves] at he
      conv_lhs => rw [he]
      ring
    _ ≤ _ := div_le_div₀ (by norm_num) hb hM hc

variable [Nonempty α]

theorem second (i : J) (hi : ∀ j, R.value j false ≤ R.value i false) :
    ∑ j, (R.value i false - R.value j false)^2 * prob R j ≤ error (Fintype.card α) - 1 := by
  have hm : 0 < ((Fintype.card α):ℝ) := by exact_mod_cast Fintype.card_pos (α:=α)
  calc
    _ ≤ ∑ j, ((2 * Real.log (Fintype.card α))^2 * prob R j + (R.P j).rank * (8 / ((Fintype.card α):ℝ))) := by
      refine sum_le_sum fun j _ => ?_
      let t := R.value i false - R.value j false
      have ht : 0 ≤ t := sub_nonneg.mpr (hi j)
      have hp := (prob_pos R j).le
      by_cases h : t ≤ 2 * Real.log (Fintype.card α)
      · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ ht h 2) hp) (by positivity)
      refine le_add_of_nonneg_of_le (by positivity) ?_
      refine (mul_le_mul_of_nonneg_left (prob_le R i j) (sq_nonneg _)).trans ?_
      rw [mul_left_comm,← neg_sub (R.value i false)]
      exact mul_le_mul_of_nonneg_left (tail hm (not_le.mp h) ht) (by positivity)
    _ = _ := by
      rw [sum_add_distrib,← Finset.mul_sum,← sum_mul,ranks R,prob_total R,error]
      field_simp
      ring

lemma maximum : ∃ i, ∀ j, R.value j false ≤ R.value i false := by
  have h : (univ : Finset J).Nonempty := by
    by_contra ht
    have hw := prob_total R
    rw [not_nonempty_iff_eq_empty.mp ht,sum_empty] at hw
    exact zero_ne_one hw
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => R.value j false) h
  exact ⟨j,fun i => hj i (mem_univ _)⟩

lemma near_top (i : J) (hi : ∀ j, R.value j false ≤ R.value i false) :
    R.value i false - (gibbs (-H) 1 H).re ≤ error (Fintype.card α) := by
  rw [prob_eval (X := H) R (fun j => R.value j false) (fun j => R.eigen j false)]
  calc
    _ = ∑ j, (R.value i false - R.value j false) * prob R j := by
      simp only [sub_mul,sum_sub_distrib,← Finset.mul_sum,prob_total R,mul_one]
    _ ≤ ∑ j, ((R.value i false - R.value j false)^2 * prob R j + prob R j) := by
      refine sum_le_sum fun j _ => ?_
      rw [← add_one_mul]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith [sq_nonneg (R.value i false - R.value j false - 1/2)]) (prob_pos R j).le
    _ ≤ error (Fintype.card α) := by
      rw [sum_add_distrib,prob_total R]
      exact add_le_of_le_sub_right (second R i hi)

end Gaps

end Kpz.Ballistic
