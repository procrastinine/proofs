import Kpz.Profile.ScatterRational

/-!
# Clearing a fractional linear change of coordinate

The homogeneous numerator and denominator both vanish at the omitted
point of a chart. This extra zero permits two charts to be combined
into a single rational representation on the entire unit circle.
-/

noncomputable section

open Polynomial
open scoped ComplexConjugate

namespace Kpz.Profile.Scatter

variable {n : ℕ} {p A B : ℂ[X]} {z : ℂ}

/-- A degree n polynomial evaluated at A/B, with denominator B^(n+1)
cleared. The additional power forces a zero also at B=0. -/
def homogenize1 (n : ℕ) (A B p : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ Finset.range (n + 1), C (p.coeff i) * A ^ i * B ^ (n + 1 - i)

lemma homogenize1_degree (p : ℂ[X]) (n : ℕ) (hA : A.natDegree ≤ 1) (hB : B.natDegree ≤ 1) :
    (homogenize1 n A B p).natDegree ≤ n + 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have h : i ≤ n + 1 := (Finset.mem_range.mp hi).le
  have hh (D : ℂ[X]) (hd : D.natDegree ≤ 1) (k : ℕ) : (D ^ k).natDegree ≤ k :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left k hd).trans_eq (Nat.mul_one k))
  exact natDegree_mul_le.trans ((Nat.add_le_add
    ((natDegree_C_mul_le _ _).trans (hh A hA i)) (hh B hB _)).trans_eq (Nat.add_sub_of_le h))

lemma homogenize1_zero (p : ℂ[X]) (n : ℕ) (A : ℂ[X]) (hz : B.eval z = 0) :
    (homogenize1 n A B p).eval z = 0 := by
  rw [homogenize1, eval_finsetSum]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h : n + 1 - i ≠ 0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
  rw [eval_mul, eval_pow, hz, zero_pow h, mul_zero]

lemma homogenize1_eval (hp : p.natDegree ≤ n) (A : ℂ[X]) (hz : B.eval z ≠ 0) :
    (homogenize1 n A B p).eval z =
      p.eval (A.eval z / B.eval z) * B.eval z ^ (n + 1) := by
  rw [homogenize1, eval_finsetSum, eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h : i ≤ n + 1 := (Finset.mem_range.mp hi).le
  rw [eval_mul, eval_mul, eval_C, eval_pow, eval_pow, div_pow, ← mul_div_assoc,
    show B.eval z ^ (n + 1) = B.eval z ^ i * B.eval z ^ (n + 1 - i) by
      rw [← pow_add, Nat.add_sub_of_le h],
    ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hz)]

/-- Conjugating on the unit circle while clearing negative powers. -/
def circleStar (n : ℕ) (p : ℂ[X]) := homogenize1 n 1 X (p.map conj)

lemma circleStar_degree (n : ℕ) (p : ℂ[X]) : (circleStar n p).natDegree ≤ n + 1 :=
  homogenize1_degree _ _ (by simp) (by simp)

lemma circleStar_eval (hp : p.natDegree ≤ n) (hz : ‖z‖ = 1) :
    (circleStar n p).eval z = conj (p.eval z) * z ^ (n + 1) := by
  have h₀ : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  rw [circleStar, homogenize1_eval (natDegree_map_le.trans hp) _ (by simpa using h₀),
    eval_one, eval_X, one_div, Complex.inv_eq_conj hz, eval_map_apply]

end Kpz.Profile.Scatter
