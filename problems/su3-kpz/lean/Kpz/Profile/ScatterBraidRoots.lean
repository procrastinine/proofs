import Kpz.Profile.ScatterSites
import Kpz.Profile.ScatterHolomorphicStrip

/-!
# Recovering a factor of a shifted product at its two roots

When shifts differ, the two zeros of one factor leave all other
factors invertible. Evaluating the product commutator there shows
that the commutant preserves both eigenspaces of the first factor.
The same calculation works at the other end of the product.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound

namespace Kpz.Profile.Scatter.Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℝ} {a b : ℂ}
  {J A B : Matrix ι ι ℂ}

abbrev shifted (A : Matrix ι ι ℂ) (x : ℂ) := A + x • 1

lemma zero_product {x : ℂ} (h : A * A = x^2 • 1) :
    shifted A (-x) * shifted A x = 0 := by
  rw [shifted, shifted, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  module

lemma shifted_unit (h : A * A = (r:ℂ)^2 • 1) {x : ℂ} (hx : x ≠ r) (hx' : x ≠ -(r:ℂ)) :
    IsUnit (shifted A x) := by
  have hp : (r:ℂ)^2 - x^2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero (fun e => hx' (by linear_combination e)) (sub_ne_zero.mpr hx.symm)
  apply IsUnit.of_mul_eq_one (((r:ℂ)^2 - x^2)⁻¹ • shifted A (-x))
  rw [Matrix.mul_smul]
  have he : shifted A x * shifted A (-x) = ((r:ℂ)^2 - x^2) • 1 := by
    rw [shifted, shifted, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    module
  rw [he, smul_smul, inv_mul_cancel₀ hp, one_smul]

def Apart (a b : ℂ) : Prop := a ≠ b ∧ |(a-b).re| < 1

lemma Apart.symm (h : Apart a b) : Apart b a := by
  refine ⟨h.1.symm, ?_⟩
  rw [← neg_sub a b, Complex.neg_re, abs_neg]
  exact h.2

lemma Apart.upper (h : Apart a b) (hr : 1 ≤ r) (hA : A * A = (r:ℂ)^2 • 1) :
    IsUnit (shifted A ((r:ℂ) - a + b)) := by
  refine shifted_unit hA (fun e => h.1 (by linear_combination -e)) ?_
  intro e
  have hl := (abs_lt.mp h.2).2
  rw [Complex.sub_re] at hl
  have he := congrArg Complex.re e
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.neg_re] at he
  linarith

lemma Apart.lower (h : Apart a b) (hr : 1 ≤ r) (hA : A * A = (r:ℂ)^2 • 1) :
    IsUnit (shifted A (-(r:ℂ) - a + b)) := by
  refine shifted_unit hA ?_ (fun e => h.1 (by linear_combination -e))
  intro e
  have hl := (abs_lt.mp h.2).1
  rw [Complex.sub_re] at hl
  have he := congrArg Complex.re e
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.neg_re] at he
  linarith

lemma off_diagonal_left {x : ℂ} (h : A * A = x^2 • 1) (hb : IsUnit B)
    (hc : Commute J (shifted A x * B)) :
    shifted A (-x) * J * shifted A x = 0 := by
  apply hb.mul_right_cancel
  rw [zero_mul, Matrix.mul_assoc, Matrix.mul_assoc, hc.eq,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, zero_product h, Matrix.zero_mul, Matrix.zero_mul]

lemma off_diagonal_right {x : ℂ} (h : A * A = x^2 • 1) (hb : IsUnit B)
    (hc : Commute J (B * shifted A x)) :
    shifted A x * J * shifted A (-x) = 0 := by
  have hz := zero_product (x := -x) (A := A) (by rwa [neg_sq])
  rw [neg_neg] at hz
  apply hb.mul_left_cancel
  rw [Matrix.mul_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hc.eq, Matrix.mul_assoc,
    Matrix.mul_assoc, hz, Matrix.mul_zero, Matrix.mul_zero]

lemma commute_of_off_diagonal {x : ℂ} (hx : x ≠ 0)
    (hp : shifted A (-x) * J * shifted A x = 0)
    (hm : shifted A x * J * shifted A (-x) = 0) : Commute J A := by
  apply sub_eq_zero.mp
  suffices (2*x) • (J*A-A*J) = 0 from
    (smul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hx)
  rw [show (2*x) • (J * A - A * J) =
      shifted A x * J * shifted A (-x) - shifted A (-x) * J * shifted A x by
      simp only [shifted, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      module, hp, hm, sub_self]

end Kpz.Profile.Scatter.Braid
