module

public import Monitored.Exterior
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Ring.Fin
public import Mathlib.Tactic.FinCases

/-!
# Pauli operators in arbitrary tensor powers

Labels add modulo phases. We keep the commutation sign and the
phase of a product separately. The completeness identity is in
matrix entries, with the identity among the operators.
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped ComplexConjugate Matrix Kronecker

namespace Monitored.Pauli

structure Frame (I P : Type) [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]
    [AddCommGroup P] where
  op : P → Matrix I I ℂ
  s : P → P → ℝ
  phase : P → P → ℂ
  size : Fintype.card P = Fintype.card I ^ 2
  twice : ∀ p : P, p + p = 0
  sign : ∀ p q, s p q = 1 ∨ s p q = -1
  symm : ∀ p q, s p q = s q p
  trivial : ∀ p, s 0 p = 1
  shift : ∀ p q, s p (p+q) = s p q
  cancel : ∀ q, ∑ p, s p q = if q = 0 then (Fintype.card I : ℝ)^2 else 0
  identity : op 0 = 1
  hermitian : ∀ p, (op p)ᴴ = op p
  square : ∀ p, op p * op p = 1
  flip : ∀ p q, op q * op p = (s p q : ℂ) • (op p * op q)
  product : ∀ p q, op p * op q = phase p q • op (p+q)
  phase_sq : ∀ p q, (phase p q)^2 = (s p q : ℂ)
  complete : ∀ i j k l, ∑ p, op p i j * op p k l =
    if i = l ∧ j = k then (Fintype.card I : ℂ) else 0

variable {I P J Q : Type} [Fintype I] [DecidableEq I] [Fintype P] [DecidableEq P]
    [AddCommGroup P] [Fintype J] [DecidableEq J] [Fintype Q] [DecidableEq Q]
    [AddCommGroup Q]

def Frame.tensor (A : Frame I P) (B : Frame J Q) : Frame (I × J) (P × Q) where
  op p := A.op p.1 ⊗ₖ B.op p.2
  s p q := A.s p.1 q.1 * B.s p.2 q.2
  phase p q := A.phase p.1 q.1 * B.phase p.2 q.2
  size := by simp [A.size, B.size, mul_pow]
  twice p := Prod.ext (A.twice _) (B.twice _)
  sign p q := by
    rcases A.sign p.1 q.1 with ha|ha <;> rcases B.sign p.2 q.2 with hb|hb <;> simp [ha,hb]
  symm p q := by rw [A.symm, B.symm]
  trivial p := by simp [A.trivial, B.trivial]
  shift p q := by simp [A.shift, B.shift]
  cancel q := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, A.cancel, B.cancel]
    rw [Fintype.card_prod, Nat.cast_mul, mul_pow]
    by_cases h : q.1 = 0
    · by_cases h' : q.2 = 0 <;> simp [Prod.ext_iff, h, h']
    · simp [Prod.ext_iff, h]
  identity := by simp [A.identity, B.identity]
  hermitian p := by rw [conjTranspose_kronecker, A.hermitian, B.hermitian]
  square p := by rw [← mul_kronecker_mul, A.square, B.square, one_kronecker_one]
  flip p q := by
    rw [← mul_kronecker_mul, A.flip, B.flip, smul_kronecker, kronecker_smul,
      smul_smul, Complex.ofReal_mul, mul_kronecker_mul]
  product p q := by
    rw [← mul_kronecker_mul, A.product, B.product, smul_kronecker, kronecker_smul, smul_smul]
    rfl
  phase_sq p q := by rw [mul_pow, A.phase_sq, B.phase_sq, Complex.ofReal_mul]
  complete i j k l := by
    rw [Fintype.sum_prod_type]
    have sw (a b c d : ℂ) : a*b*(c*d) = a*c*(b*d) := by ring
    simp only [kroneckerMap_apply]
    conv_lhs => enter [2, p, 2, q]; rw [sw]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, A.complete, B.complete]
    rw [Fintype.card_prod, Nat.cast_mul]
    simp only [Prod.ext_iff]
    split_ifs <;> simp_all

abbrev Bit := Fin 2
abbrev Label := Bit × Bit

/-- Labels 00, 10, 01 and 11 represent I, X, Z and Y. -/
def spin (p : Label) : Matrix Bit Bit ℂ := Matrix.of fun i j =>
  if p.1 = 0 then
    if i = j then if p.2 = 0 ∨ i = 0 then 1 else -1 else 0
  else if i = j then 0 else if p.2 = 0 then 1 else if i = 0 then -Complex.I else Complex.I

def sign (p q : Label) : ℝ := if p = 0 ∨ q = 0 ∨ p = q then 1 else -1

def factor (p q : Label) : ℂ :=
  if p = 0 ∨ q = 0 ∨ p = q then 1
  else if (p.1 = 0 ∧ q.2 = 0) ∨ (p.2 = 0 ∧ q.1 = 1) ∨ (p = (1,1) ∧ q.1 = 0)
    then Complex.I else -Complex.I

set_option maxHeartbeats 1200000 in
def qubit : Frame Bit Label where
  op := spin
  s := sign
  phase := factor
  size := by decide
  twice := by decide
  sign p q := by unfold sign; split <;> simp
  symm p q := by simp [sign, eq_comm, or_left_comm]
  trivial p := by simp [sign]
  shift := by
    change ∀ p q : Fin 2 × Fin 2, _
    norm_num [sign, Prod.forall, Fin.forall_fin_two, Prod.ext_iff]
  cancel := by
    norm_num [sign, Label, Bit, Prod.forall, Fin.forall_fin_two,
      Prod.ext_iff, Fintype.sum_prod_type, Fin.sum_univ_two]
  identity := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spin]
  hermitian := by
    simp [← Matrix.ext_iff, spin, Label, Bit, Prod.forall, Fin.forall_fin_two]
  square := by
    norm_num [← Matrix.ext_iff, Matrix.mul_apply, Matrix.one_apply, spin, Label, Bit, Prod.forall,
      Fin.forall_fin_two, Fin.sum_univ_two, Complex.I_mul_I]
  flip := by
    norm_num [← Matrix.ext_iff, Matrix.mul_apply, spin, sign, Label, Bit, Prod.forall, Prod.ext_iff,
      Fin.forall_fin_two, Fin.sum_univ_two, Complex.I_mul_I]
  product := by
    norm_num [← Matrix.ext_iff, Matrix.mul_apply, spin, factor, Label, Bit, Prod.forall,
      Prod.ext_iff, Fin.forall_fin_two, Fin.sum_univ_two, Complex.I_mul_I]
  phase_sq p q := by unfold factor sign; split_ifs <;> simp [Complex.I_sq]
  complete := by
    norm_num [spin, Label, Bit, Fintype.sum_prod_type,
      Fin.forall_fin_two, Fin.sum_univ_two, Complex.I_mul_I]

/-- Keeping the index types together with the operators allows recursion on qubit count. -/
structure System where
  H : Type
  labels : Type
  [space : Fintype H]
  [decH : DecidableEq H]
  [terms : Fintype labels]
  [decP : DecidableEq labels]
  [group : AddCommGroup labels]
  operators : Frame H labels

attribute [instance] System.space System.terms System.decH System.decP System.group

def qubits : ℕ → System
  | 0 => { H := Bit, labels := Label, operators := qubit }
  | n+1 =>
    let S := qubits n
    { H := S.H × Bit, labels := S.labels × Label, operators := S.operators.tensor qubit }

theorem qubits_dimension (n : ℕ) : Fintype.card (qubits n).H = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card ((qubits n).H × Bit) = _
    rw [Fintype.card_prod, ih, pow_succ _ (n+1)]
    rfl

end Monitored.Pauli
