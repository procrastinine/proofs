module

public import Mbl.Counting.Law

/-!
# Stability of the two-measurement law

Replacing the evolution by a nearby unitary changes the probability of
any event by at most the operator norm of the difference. Positivity gives
a quadratic bound for each pair of outcomes. Summing it uses the total
mass estimate, so the bound does not depend on the number of outcomes
or the dimension of the spin space.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Transfer

open Finset Matrix Mbl.TraceBasis Mbl.Counting
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ} {σ U V : Matrix K K ℂ}

open scoped Classical in
/-- The total weight of an event in the pair of measurement outcomes. -/
def event (P : I → Matrix K K ℂ) (σ U : Matrix K K ℂ) (A : I → I → Prop) : ℝ :=
  ∑ i, ∑ j, if A i j then joint P σ U i j else 0

omit [DecidableEq K] in
private lemma mass_difference (hσ : σ.PosSemidef) (B C : Matrix K K ℂ) (r : ℝ) :
    4*r*(mass σ B - mass σ C) ≤ r^2 * mass σ (B+C) + 4 * mass σ (B-C) := by
  have h := mass_nonneg hσ (r • (B+C) - (2:ℝ) • (B-C))
  simp only [mass,star_sub,star_add,star_smul,star_trivial,mul_sub,sub_mul,mul_add,add_mul,
    smul_mul_assoc,mul_smul_comm,trace_sub,trace_add,trace_smul,Complex.sub_re,Complex.add_re,
    Complex.smul_re,smul_eq_mul] at h ⊢
  linarith only [h]

omit [DecidableEq K] [Fintype I] in
private lemma joint_difference (hσ : σ.PosSemidef) (U V : Matrix K K ℂ)
    (r : ℝ) (i j : I) :
    4*r*|joint P σ U i j - joint P σ V i j| ≤
      r^2 * joint P σ (U+V) i j + 4 * joint P σ (U-V) i j := by
  simp only [joint,mul_add,add_mul,mul_sub,sub_mul]
  rcases le_total 0 (mass σ (P j * U * P i) - mass σ (P j * V * P i)) with h | h
  · rw [abs_of_nonneg h]
    exact mass_difference hσ _ _ r
  · rw [abs_of_nonpos h]
    simpa only [neg_sq,mul_neg,neg_mul] using
      mass_difference hσ (P j * U * P i) (P j * V * P i) (-r)

/-- The full joint distributions differ in ℓ¹ by at most twice the
operator norm of the change in the unitary. -/
theorem joint_variation (hp : Projective P) (hσ : σ.PosSemidef) (ht : trace σ = 1)
    (hU : U ∈ unitary (Matrix K K ℂ)) (hV : V ∈ unitary (Matrix K K ℂ)) :
    (∑ i, ∑ j, |joint P σ U i j - joint P σ V i j|) ≤ 2 * ‖U - V‖ := by
  by_cases he : U = V
  · simp [he]
  have hr := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have : Nonempty K := by
    by_contra! h
    simp [trace] at ht
  have h := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    joint_difference (P := P) hσ U V ‖U-V‖ i j
  simp only [sum_add_distrib,← Finset.mul_sum] at h
  have h₂ : ‖U+V‖ ≤ 2 := (norm_add_le _ _).trans_eq (by
    rw [CStarRing.norm_of_mem_unitary hU,CStarRing.norm_of_mem_unitary hV,one_add_one_eq_two])
  have h₃ := (joint_norm_bound hp hσ ht (U+V)).trans
    (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)
  have h₄ := (mul_le_mul_of_nonneg_left h₃ (sq_nonneg ‖U-V‖))
  apply le_of_mul_le_mul_left _ (show 0 < 4 * ‖U-V‖ by positivity)
  linarith only [h,h₄,joint_norm_bound hp hσ ht (U-V)]

theorem event_dist (hp : Projective P) (hσ : σ.PosSemidef) (ht : trace σ = 1)
    (hU : U ∈ unitary (Matrix K K ℂ)) (hV : V ∈ unitary (Matrix K K ℂ))
    (A : I → I → Prop) :
    |event P σ U A - event P σ V A| ≤ ‖U - V‖ := by
  classical
  have h0 : (∑ i, ∑ j, (joint P σ U i j - joint P σ V i j)) = 0 := by
    simp only [sum_sub_distrib,joint_normalized hp ht hU,joint_normalized hp ht hV,sub_self]
  have h : |2 * (event P σ U A - event P σ V A) -
      ∑ i, ∑ j, (joint P σ U i j - joint P σ V i j)| ≤
      ∑ i, ∑ j, |joint P σ U i j - joint P σ V i j| := by
    simp only [event,← sum_sub_distrib,Finset.mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
    by_cases ha : A i j
    · simp only [ite_eq_left ha,two_mul,add_sub_cancel_right,le_refl]
    · simp only [ite_eq_right ha,sub_zero,mul_zero,zero_sub,abs_neg,le_refl]
  rw [h0,sub_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  exact le_of_mul_le_mul_left (h.trans (joint_variation hp hσ ht hU hV)) (by norm_num)

end Mbl.Heisenberg.Transfer
