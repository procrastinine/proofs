module

public import Quench.Potts.InversionRemainder
public import Quench.Potts.Analytic.PartialTrace
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The homogeneous polynomial in the inversion estimate

The degree is twice the circumference. Swapping the two weights
transposes the polynomial even away from the inversion relation.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Inversion

open Matrix
open scoped Matrix.Norms.L2Operator

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ} {u r : ℂ}

/-- The mean-zero auxiliary trace as a polynomial in independent weights. -/
def errorPolynomial (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) (u r : ℂ) :
    Matrix (Word C n) (Word C n) ℂ :=
  Matrix.of fun a b => (chain u r a b).trace

theorem error_eq (hn : 0 < n) (h : u + r = -(Fintype.card C : ℂ) * u * r) :
    remainder C n u r = errorPolynomial C n u r := by
  ext a b
  exact projected_trace hn h a b

theorem projected_scale (d u r : ℂ) (a b : C) :
    projected (d*u) (d*r) a b = (d^2) • projected u r a b := by
  by_cases hab : a = b
  · simp [hab]
  ext j k
  simp only [projected_eq hab, Matrix.smul_apply, smul_eq_mul, vec]
  ring

theorem error_scale (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) (d u r : ℂ) :
    errorPolynomial C n (d*u) (d*r) = (d^(2*n)) • errorPolynomial C n u r := by
  ext a b
  simp only [errorPolynomial, of_apply, chain, projected_scale, ringProduct_smul, prod_const,
    card_univ, Fintype.card_fin, Matrix.trace_smul, Matrix.smul_apply, pow_mul]

theorem projected_star (a b j k : C) :
    star (projected u r a b j k) = projected (star r) (star u) b a j k := by
  by_cases hab : a = b
  · simp [hab]
  simp only [projected_eq hab, projected_eq (Ne.symm hab), vec, star_add, star_mul, mean_star, card_star]
  ring

theorem chain_star (a b : Word C n) (j k : C) :
    star (chain u r a b j k) = chain (star r) (star u) b a j k := by
  induction n generalizing j with
  | zero => simp [chain, ringProduct, Matrix.one_apply]
  | succ n ih =>
    rw [chain_cons, chain_cons, Matrix.mul_apply, Matrix.mul_apply, star_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [star_mul, projected_star, ih, mul_comm]

theorem error_star (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) (u r : ℂ) :
    (errorPolynomial C n u r)ᴴ = errorPolynomial C n (star r) (star u) := by
  ext a b
  simp only [conjTranspose_apply, errorPolynomial, of_apply, Matrix.trace, Matrix.diag_apply,
    star_sum, chain_star]

omit [DecidableEq C] in
theorem Boundary.conjugate (h : Boundary C u r) : Boundary C (star u) (star r) := by
  constructor
  · simpa only [star_star, mul_comm r] using h.radius
  · rw [← star_add, star_star, star_star, mul_comm u, mul_comm (u+r)]
    exact h.balance

theorem right_edge [Nonempty C] (hn : 0 < n) (h : Boundary C u r) :
    ‖errorPolynomial C n u r‖ ≤ (Fintype.card C : ℝ) - 1 :=
  h.partial_trace hn

theorem left_edge [Nonempty C] (hn : 0 < n) (h : Boundary C r u) :
    ‖errorPolynomial C n u r‖ ≤ (Fintype.card C : ℝ) - 1 := by
  rw [← l2_opNorm_conjTranspose, error_star]
  exact right_edge hn h.conjugate


variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Entrywise differentiability, with the Euclidean operator norm on matrices. -/
theorem matrix_diff {D : Type*} [Fintype D] [DecidableEq D]
    {M : X → Matrix D D ℂ} (h : ∀ i j, Differentiable ℂ fun z => M z i j) :
    Differentiable ℂ M := by
  have he : M = fun z => ∑ i, ∑ j, M z i j • (Matrix.single i j (1:ℂ)) := by
    funext z
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [he]
  exact Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ =>
    (h i j).smul (differentiable_const _)

theorem chain_diff (a b : Word C n) (j k : C) :
    Differentiable ℂ (fun z : ℂ × ℂ => chain z.1 z.2 a b j k) := by
  induction n generalizing j with
  | zero =>
    simp only [chain, ringProduct, List.ofFn_zero, List.prod_nil]
    exact differentiable_const _
  | succ n ih =>
    simp only [chain_cons, Matrix.mul_apply]
    refine Differentiable.fun_sum fun i _ => Differentiable.mul ?_ (ih _ _ i)
    by_cases hab : a 0 = b 0
    · simp [hab, differentiable_const]
    · simp only [projected_eq hab, vec]
      fun_prop

theorem error_diff (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) :
    Differentiable ℂ (fun z : ℂ × ℂ => errorPolynomial C n z.1 z.2) := by
  apply matrix_diff
  intro a b
  simp only [errorPolynomial, of_apply, Matrix.trace, Matrix.diag_apply]
  exact Differentiable.fun_sum fun j _ => chain_diff a b j j
end Quench.Potts.Inversion
end
