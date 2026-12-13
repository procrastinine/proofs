module

public import Monitored.Bridges
public import Mathlib.Analysis.Real.Sqrt

/-!
# The cost of redistributing short bonds

By tensorizing the Hellinger distance, replacing m short-bond
probabilities by nearby ones has a cost of order the square root
of m times the individual perturbation. Common deterministic
coordinates are allowed.
-/

@[expose] public section
noncomputable section

open Finset

namespace Monitored.Bonds

variable {E : Type*} (P Q : Bonds E)

def fidelity (e : E) : ℝ := ∑ b, √(P.factor e b) * √(Q.factor e b)

def change (e : E) : ℝ :=
  (√(P.p e) - √(Q.p e)) ^ 2 + (√(1-P.p e) - √(1-Q.p e)) ^ 2

theorem fidelity_nonneg (e : E) : 0 ≤ P.fidelity Q e :=
  sum_nonneg fun _ _ => by positivity

theorem fidelity_identity (e : E) : 2 * (1 - P.fidelity Q e) = P.change Q e := by
  simp [fidelity, factor, change]
  nlinarith only [Real.sq_sqrt (P.nonneg e), Real.sq_sqrt (Q.nonneg e),
    Real.sq_sqrt (sub_nonneg.mpr (P.le_one e)),
    Real.sq_sqrt (sub_nonneg.mpr (Q.le_one e))]

theorem change_nonneg (e : E) : 0 ≤ P.change Q e := by unfold change; positivity

theorem fidelity_le_one (e : E) : P.fidelity Q e ≤ 1 := by
  linarith [P.fidelity_identity Q e, P.change_nonneg Q e]

private theorem diff_sq (a b : ℝ) : (a - b) * (a + b) = a^2 - b^2 := by ring

theorem sqrt_change {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    (√p - √q)^2 ≤ (p - q)^2 / p := by
  have h : p ≤ (√p + √q)^2 := by
    nlinarith [Real.sq_sqrt hp.le, Real.sq_sqrt hq,
      mul_nonneg (Real.sqrt_nonneg p) (Real.sqrt_nonneg q)]
  rw [le_div_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
  rw [← mul_pow, diff_sq, Real.sq_sqrt hp.le, Real.sq_sqrt hq]

theorem change_le (e : E) (h : 0 < P.p e) (h' : P.p e < 1) :
    P.change Q e ≤ (P.p e - Q.p e)^2 / (P.p e * (1-P.p e)) := by
  apply (add_le_add (sqrt_change h (Q.nonneg e))
    (sqrt_change (sub_pos.mpr h') (sub_nonneg.mpr (Q.le_one e)))).trans_eq
  have hp := sub_pos.mpr h'
  field_simp
  ring

theorem tensor_fidelity (s : Finset E) :
    2 * (1 - ∏ e ∈ s, P.fidelity Q e) ≤ ∑ e ∈ s, P.change Q e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    rw [prod_insert he, sum_insert he, ← fidelity_identity]
    have h : (∏ e ∈ s, P.fidelity Q e) ≤ 1 := prod_le_one₀
      (fun _ _ => P.fidelity_nonneg _ _) (fun _ _ => P.fidelity_le_one _ _)
    nlinarith [mul_nonneg (sub_nonneg.mpr (P.fidelity_le_one Q e)) (sub_nonneg.mpr h)]

variable [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
theorem factor_nonneg (e : E) (b : Bool) : 0 ≤ P.factor e b := by
  cases b
  · exact sub_nonneg.mpr (P.le_one _)
  · exact P.nonneg _

theorem fidelity_product :
    ∑ x, √(P.weight x) * √(Q.weight x) = ∏ e, P.fidelity Q e := by
  unfold fidelity weight
  rw [Fintype.prod_sum (κ := fun _ => Bool)]
  refine sum_congr rfl fun x _ => ?_
  rw [Real.sqrt_prod _ (fun _ _ => P.factor_nonneg _ _),
      Real.sqrt_prod _ (fun _ _ => Q.factor_nonneg _ _), prod_mul_distrib]

theorem hellinger :
    ∑ x, (√(P.weight x) - √(Q.weight x)) ^ 2 ≤ ∑ e, P.change Q e := by
  simp only [sub_sq, Real.sq_sqrt (P.weight_nonneg _), Real.sq_sqrt (Q.weight_nonneg _),
    sum_add_distrib, sum_sub_distrib, normalized, mul_assoc, ← mul_sum, fidelity_product]
  linarith [P.tensor_fidelity Q univ]

theorem replacement (A : Sample E → Prop) :
    (P.prob A - Q.prob A)^2 ≤ 4 * ∑ e, P.change Q e := by
  let g := fun x => √(P.weight x) - √(Q.weight x)
  let h := fun x => (√(P.weight x) + √(Q.weight x)) * flag (A x)
  have he : P.prob A - Q.prob A = ∑ x, g x * h x := by
    rw [prob, prob, avg, avg, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    dsimp [g, h]
    rw [← mul_assoc, diff_sq, Real.sq_sqrt (P.weight_nonneg _),
      Real.sq_sqrt (Q.weight_nonneg _), sub_mul]
  have hh : (∑ x, h x ^ 2) ≤ 4 := by
    calc
      _ ≤ ∑ x, (2 * P.weight x + 2 * Q.weight x) := by
        apply sum_le_sum
        intro x _
        dsimp [h]
        rw [mul_pow, flag_sq]
        apply (mul_le_of_le_one_right (sq_nonneg _) (flag_le _)).trans
        nlinarith [sq_nonneg (g x), Real.sq_sqrt (P.weight_nonneg x),
          Real.sq_sqrt (Q.weight_nonneg x)]
      _ = 4 := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, normalized, normalized]; norm_num
  rw [he, mul_comm 4]
  exact (sum_mul_sq_le_sq_mul_sq _ g h).trans
    (mul_le_mul (P.hellinger Q) hh (sum_nonneg fun _ _ => sq_nonneg _)
      (sum_nonneg fun _ _ => P.change_nonneg _ _))

end Monitored.Bonds
