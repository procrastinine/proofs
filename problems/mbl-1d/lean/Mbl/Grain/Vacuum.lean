module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Local vacuum weight of an almost invariant subspace

Consider a subspace with projection Q. An operator X sends vectors
from that subspace out of it with norm at most ‖(1-Q) X Q‖. A family
of such operators can remove particles one at a time. The error paid
at a site is independent of the number of sites already emptied.

The proof is in a C*-algebra and applies also on infinite Hilbert spaces.
No basis of eigenvectors, number conservation or spectral gap is assumed.
-/

@[expose] public section

noncomputable section

namespace Mbl.Grain

variable {E : Type*} [NormedRing E]

def leakage (Q X : E) : ℝ := ‖(1 - Q) * X * Q‖

lemma leakage_nonneg (Q X : E) : 0 ≤ leakage Q X := norm_nonneg _

lemma split (Q P X : E) :
    P * (X * Q) = P * Q * (X * Q) + P * ((1 - Q) * X * Q) := by
  rw [mul_assoc P Q _, ← mul_add, ← mul_assoc Q, ← add_mul, ← add_mul,
    add_sub_cancel, one_mul]

theorem restrict_product (Q P X : E) :
    ‖P * (X * Q)‖ ≤ ‖P * Q‖ * ‖X * Q‖ + ‖P‖ * leakage Q X := by
  rw [split]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

theorem leakage_mul (Q A B : E) :
    leakage Q (A * B) ≤ leakage Q A * ‖B * Q‖ + ‖(1-Q) * A‖ * leakage Q B := by
  rw [leakage, ← mul_assoc, mul_assoc _ B Q]
  exact restrict_product Q ((1-Q)*A) B

lemma contract {A B : E} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) : ‖A * B‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

variable [StarRing E] [CStarRing E]

private lemma norm_split {A B C : E} (he : star A * A = star B * B + star C * C) :
    ‖A‖^2 ≤ ‖B‖^2 + ‖C‖^2 := by
  simp only [sq, ← CStarRing.norm_star_mul_self, he]
  exact norm_add_le _ _

/-- P selects the old empty interval and R includes one further site.
The two terms in the identity are the empty and occupied parts at that
site. Only the occupied part needs to be lowered by X. -/
theorem vacuum_step {Q P R X : E} (hQ : ‖Q‖ ≤ 1) (hR : ‖R‖ ≤ 1) (hX : ‖X‖ ≤ 1)
    (hs : star P * P = star R * R + star (R * X) * (R * X)) :
    ‖P * Q‖ ≤ Real.sqrt 2 * ‖R * Q‖ + leakage Q X := by
  have h₁ : star (P*Q) * (P*Q) = star (R*Q) * (R*Q) +
      star (R*(X*Q)) * (R*(X*Q)) := by
    rw [← mul_assoc R X Q, star_mul, star_mul, star_mul, ← mul_assoc, mul_assoc (star Q)
      (star P), hs, mul_add, add_mul]
    simp only [mul_assoc]
  have h₂ : ‖R*(X*Q)‖ ≤ ‖R*Q‖ + leakage Q X := by
    refine (restrict_product Q R X).trans ?_
    exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) (contract hX hQ))
      (mul_le_of_le_one_left (leakage_nonneg _ _) hR)
  have h₃ : 1 ≤ Real.sqrt 2 := by
    exact Real.one_le_sqrt.mpr (by norm_num)
  have hl := leakage_nonneg Q X
  refine le_of_sq_le_sq ((norm_split h₁).trans ?_) (by positivity)
  refine (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)).trans ?_
  rw [add_sq, add_sq, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith only [mul_le_mul_of_nonneg_right h₃ (mul_nonneg (norm_nonneg (R*Q)) hl)]

/-- A finite prefix of any length. This estimate includes every
individual leakage with its own weight. -/
theorem vacuum_prefix {Q : E} {P X : ℕ → E} (hQ : ‖Q‖ ≤ 1)
    (hP : ∀ j, ‖P (j+1)‖ ≤ 1) (hX : ∀ j, ‖X j‖ ≤ 1)
    (hs : ∀ j, star (P j) * P j = star (P (j+1)) * P (j+1) +
      star (P (j+1) * X j) * (P (j+1) * X j)) (m : ℕ) :
    ‖P 0 * Q‖ ≤ Real.sqrt 2 ^ m * ‖P m * Q‖ +
      ∑ j ∈ Finset.range m, Real.sqrt 2 ^ j * leakage Q (X j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := mul_le_mul_of_nonneg_left (vacuum_step hQ (hP m) (hX m) (hs m))
      (by positivity : 0 ≤ Real.sqrt 2 ^ m)
    rw [Finset.sum_range_succ, pow_succ]
    linarith

end Mbl.Grain
