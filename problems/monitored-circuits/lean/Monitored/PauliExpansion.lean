module

public import Monitored.Pauli

/-!
# The squared Pauli coefficients of a pure vector

The signed sum identity implies a formula for the sum of products over
all commuting pairs. The vector may have arbitrary norm, including zero.
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped ComplexConjugate Matrix

namespace Monitored.Pauli

variable {I P : Type} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]
    [AddCommGroup P] (A : Frame I P)

abbrev Ket (I : Type) := Matrix I Unit ℂ

def weight (v : Ket I) := mass v

def eval (v : Ket I) (M : Matrix I I ℂ) : ℂ := (vᴴ * M * v) () ()

omit [DecidableEq I] in
theorem eval_add (v : Ket I) (M N : Matrix I I ℂ) :
    eval v (M+N) = eval v M + eval v N := by
  simp [eval, Matrix.mul_add, Matrix.add_mul]

omit [DecidableEq I] in
theorem eval_smul (v : Ket I) (M : Matrix I I ℂ) (c : ℂ) :
    eval v (c • M) = c * eval v M := by
  simp [eval]

theorem eval_one (v : Ket I) : eval v 1 = ↑(weight v) := by
  simp [weight, eval, mass_gram, Matrix.trace]

omit [DecidableEq I] in
theorem eval_apply (v : Ket I) (M N : Matrix I I ℂ) :
    eval (N * v) M = eval v (Nᴴ * M * N) := by
  simp only [eval, conjTranspose_mul, Matrix.mul_assoc]

def Frame.coord (v : Ket I) (p : P) : ℝ := (eval v (A.op p)).re

theorem Frame.coord_coe (v : Ket I) (p : P) :
    (A.coord v p : ℂ) = eval v (A.op p) := by
  apply Complex.conj_eq_iff_re.mp
  have h : (vᴴ * A.op p * v)ᴴ = vᴴ * A.op p * v := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, A.hermitian, Matrix.mul_assoc]
  simpa [eval] using congrArg (fun M => M () ()) h

@[simp]
theorem Frame.coord_zero (v : Ket I) : A.coord v 0 = weight v := by
  simp [coord, A.identity, eval_one]

theorem Frame.expand (M : Matrix I I ℂ) :
    ∑ p, (M * A.op p).trace • A.op p = (Fintype.card I : ℂ) • M := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, diag_apply,
    Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset P)) (t := (univ : Finset I))]
  simp only [← Finset.mul_sum, A.complete]
  simp [and_comm, ite_and, mul_comm]

theorem Frame.expand_pure (v : Ket I) :
    ∑ p, (A.coord v p : ℂ) • A.op p = (Fintype.card I : ℂ) • (v * vᴴ) := by
  rw [← A.expand (v * vᴴ)]
  refine sum_congr rfl fun p _ => ?_
  rw [Matrix.mul_assoc, trace_mul_comm, A.coord_coe]
  simp [eval, Matrix.trace]

theorem Frame.conjugate (p q : P) :
    A.op p * A.op q * A.op p = (A.s p q : ℂ) • A.op q := by
  rw [Matrix.mul_assoc, A.flip p q, Matrix.mul_smul, ← Matrix.mul_assoc,
    A.square, Matrix.one_mul]

theorem Frame.signed_squares (v : Ket I) (q : P) :
    ∑ p, A.s q p * A.coord v p ^ 2 = Fintype.card I * (A.coord v q)^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
    A.coord_coe]
  have h := congrArg (eval (A.op q * v)) (A.expand_pure v)
  have e : eval (A.op q * v) (v * vᴴ) = eval v (A.op q) ^ 2 := by
    rw [eval_apply, A.hermitian]
    have he : vᴴ * (A.op q * (v * vᴴ) * A.op q) * v =
        (vᴴ * A.op q * v) * (vᴴ * A.op q * v) := by simp only [Matrix.mul_assoc]
    unfold eval
    rw [he, Matrix.mul_apply, Fintype.sum_unique, sq]
  have hs (f : P → Matrix I I ℂ) :
      eval (A.op q * v) (∑ p, f p) = ∑ p, eval (A.op q * v) (f p) := by
    simp only [eval, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  rw [hs, eval_smul, e] at h
  rw [← h]
  refine sum_congr rfl fun p _ => ?_
  rw [eval_smul, eval_apply, A.hermitian, A.conjugate, eval_smul, A.coord_coe]
  ring

theorem Frame.squares (v : Ket I) :
    ∑ p, A.coord v p ^ 2 = Fintype.card I * weight v ^ 2 := by
  simpa [A.trivial] using A.signed_squares v 0

def Frame.fourth (v : Ket I) : ℝ := ∑ q, A.coord v q ^ 4

def Frame.stat (v : Ket I) : ℝ := A.fourth v / Fintype.card I

theorem Frame.mixed (v : Ket I) :
    ∑ p, ∑ q, A.coord v q ^ 2 * A.coord v (p + q) ^ 2 =
      (Fintype.card I : ℝ)^2 * weight v ^ 4 := by
  rw [sum_comm]
  have h (q : P) : (∑ p, A.coord v (p+q)^2) = ∑ p, A.coord v p ^ 2 :=
    Equiv.sum_comp (Equiv.addRight q) (fun p => A.coord v p ^ 2)
  simp only [← Finset.mul_sum, h, A.squares, ← Finset.sum_mul]
  ring

theorem Frame.mixed_signed (v : Ket I) :
    ∑ p, ∑ q, A.s p q * (A.coord v q ^ 2 * A.coord v (p + q) ^ 2) =
      Fintype.card I * A.fourth v := by
  rw [sum_comm, fourth, Finset.mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have h : (∑ p, A.s p q * A.coord v (p+q)^2) = Fintype.card I * A.coord v q ^ 2 := by
    rw [← A.signed_squares v q, ← Equiv.sum_comp (Equiv.addRight q)
      (fun p => A.s q p * A.coord v p ^ 2)]
    refine sum_congr rfl fun p _ => ?_
    simp only [Equiv.coe_addRight, add_comm p q, A.shift, A.symm p q]
  simp_rw [mul_left_comm (A.s _ _) (A.coord v q ^ 2)]
  rw [← Finset.mul_sum, h]
  ring

theorem Frame.pure_signed (v : Ket I) :
    ∑ p, ∑ q, A.s p q * A.coord v q ^ 4 =
      (Fintype.card I : ℝ)^2 * weight v ^ 4 := by
  rw [sum_comm]
  simp [← Finset.sum_mul, A.cancel]

/-- The part of the average over sign-reversing pairs. -/
theorem Frame.anticommuting (v : Ket I) :
    ∑ p, ∑ q, (1 - A.s p q)/2 * (A.coord v q ^ 2 * A.coord v (p + q) ^ 2) =
      ((Fintype.card I : ℝ)^2 * weight v ^ 4 - Fintype.card I * A.fourth v) / 2 := by
  simp only [div_mul_eq_mul_div, sub_mul, one_mul, ← Finset.sum_div, sum_sub_distrib,
    A.mixed, A.mixed_signed]

theorem Frame.commuting (v : Ket I) :
    ∑ p, ∑ q, (1 + A.s p q)/2 * (A.coord v q ^ 2 * A.coord v (p + q) ^ 2) =
      ((Fintype.card I : ℝ)^2 * weight v ^ 4 + Fintype.card I * A.fourth v) / 2 := by
  simp only [div_mul_eq_mul_div, add_mul, one_mul, ← Finset.sum_div, sum_add_distrib,
    A.mixed, A.mixed_signed]

end Monitored.Pauli
