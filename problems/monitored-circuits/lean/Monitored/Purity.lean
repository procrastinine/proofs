module

public import Monitored.Exterior
public import Mathlib.Analysis.Matrix.Order

/-!
# A binary split of a density matrix
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate

namespace Monitored.Purity

variable {I : Type} [Fintype I] [LinearOrder I] {R A : Matrix I I ℂ}

/-- With sign η the unnormalized reference matrix is (R + η A)/2. -/
structure Split (R A : Matrix I I ℂ) : Prop where
  state : R.PosSemidef
  unit : R.trace = 1
  herm : A.IsHermitian
  plus : (R+A).PosSemidef
  minus : (R-A).PosSemidef

omit [LinearOrder I] in
theorem tr_real (h : A.IsHermitian) : (↑A.trace.re : ℂ) = A.trace := by
  rw [← Complex.conj_eq_iff_re, ← Complex.star_def, ← trace_conjTranspose, h.eq]

omit [LinearOrder I] in
theorem tr_product (h : A.IsHermitian) (h' : R.IsHermitian) :
    (↑(R * A).trace.re : ℂ) = (R * A).trace := by
  rw [← Complex.conj_eq_iff_re, ← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul,
    h.eq, h'.eq, trace_mul_comm]

omit [LinearOrder I] in
theorem mass_sq (h : A.IsHermitian) : (↑(mass A) : ℂ) = (A * A).trace := by
  rw [mass_gram, h.eq]

theorem mass_le_trace_sq (h : A.PosSemidef) : mass A ≤ A.trace.re ^ 2 := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  change A = Bᴴ * B at hB
  rw [hB, ← mass_gram, Complex.ofReal_re]
  linarith [wedge_mass_identity B, mass_nonneg (wedge B)]

omit [LinearOrder I] in
theorem mass_comb (h : A.IsHermitian) (h' : R.IsHermitian) (z : ℝ) :
    mass (R + z • A) = mass R + 2*z*(R*A).trace.re + z^2 * mass A := by
  apply Complex.ofReal_injective
  have hz := h'.add (h.smul (show IsSelfAdjoint z from rfl))
  rw [mass_sq hz]
  push_cast
  rw [mass_sq h, mass_sq h', tr_product h h']
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add,
    trace_smul, Complex.real_smul, trace_mul_comm A R]
  ring

omit [LinearOrder I] in
theorem mass_diff (h : A.IsHermitian) (h' : R.IsHermitian) (z : ℝ) :
    mass (R - z • A) = mass R - 2*z*(R*A).trace.re + z^2 * mass A := by
  rw [sub_eq_add_neg, ← neg_smul, mass_comb h h']
  ring

omit [LinearOrder I] in
theorem mass_tri (h : A.IsHermitian) (h' : R.IsHermitian) (z : ℝ) :
    mass (R - z • A) ≤ 2*(mass R + z^2 * mass A) := by
  have hl := mass_nonneg (R + z • A)
  rw [mass_comb h h'] at hl
  rw [mass_diff h h']
  linarith

def bias (A : Matrix I I ℂ) := A.trace.re

def residual (R A : Matrix I I ℂ) := A - bias A • R

def q (R A : Matrix I I ℂ) := mass (residual R A)

def y (R A : Matrix I I ℂ) := (R * residual R A).trace.re

def r (A : Matrix I I ℂ) := 1 - bias A ^ 2

def post (R A : Matrix I I ℂ) (t : ℝ) :=
  (1 + t*bias A)⁻¹ • (R + t • A)

def change (x y q t : ℝ) := 2*(t/(1 + t*x))*y + (t/(1+t*x))^2*q

namespace Split

variable (S : Split R A)
include S

theorem purity_le : mass R ≤ 1 := by
  simpa [S.unit] using mass_le_trace_sq S.state

omit [LinearOrder I] in
theorem hermitian : (residual R A).IsHermitian :=
  S.herm.sub (S.state.isHermitian.smul (show IsSelfAdjoint (bias A) from rfl))

omit [LinearOrder I] in
theorem bias_bound : -1 ≤ bias A ∧ bias A ≤ 1 := by
  have hp := (Complex.nonneg_iff.mp S.plus.trace_nonneg).1
  have hm := (Complex.nonneg_iff.mp S.minus.trace_nonneg).1
  simp only [trace_add, trace_sub, S.unit, Complex.add_re, Complex.sub_re, Complex.one_re] at hp hm
  unfold bias
  constructor <;> linarith

omit [LinearOrder I] in
theorem r_nonneg : 0 ≤ r A := by
  obtain ⟨hl,hr⟩ := S.bias_bound
  unfold r
  nlinarith

theorem y_le : y R A ^ 2 ≤ q R A := by
  have ha := mass_nonneg (residual R A - y R A • R)
  rw [mass_diff S.state.isHermitian S.hermitian, trace_mul_comm] at ha
  change 0 ≤ q R A - 2*y R A * y R A + y R A ^ 2 * mass R at ha
  nlinarith [mul_le_mul_of_nonneg_left S.purity_le (sq_nonneg (y R A))]

omit S [LinearOrder I] in
theorem r_le : r A ≤ 1 := sub_le_self _ (sq_nonneg _)

theorem q_le : q R A ≤ 4 * r A ^ 2 := by
  have ⟨hl,hr⟩ := S.bias_bound
  have h := S.r_nonneg
  rcases le_total (bias A) 0 with hneg|hpos
  · have he : residual R A = (R+A) - (1 + bias A) • R := by
      rw [residual, add_smul, one_smul]
      abel
    have hp := mass_le_trace_sq S.plus
    rw [trace_add, S.unit, Complex.add_re, Complex.one_re] at hp
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 1+bias A)
      (by unfold r; nlinarith : 1+bias A ≤ r A) 2
    change mass (R+A) ≤ (1 + bias A)^2 at hp
    rw [q, he]
    refine (mass_tri S.state.isHermitian S.plus.isHermitian _).trans ?_
    linarith [mul_le_mul_of_nonneg_left S.purity_le (sq_nonneg (1+bias A))]
  · have he : -residual R A = (R-A) - (1 - bias A) • R := by
      rw [residual, sub_smul, one_smul]
      abel
    have hm := mass_le_trace_sq S.minus
    rw [trace_sub, S.unit, Complex.sub_re, Complex.one_re] at hm
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 1-bias A)
      (by unfold r; nlinarith : 1-bias A ≤ r A) 2
    change mass (R-A) ≤ (1 - bias A)^2 at hm
    have hneg : mass (-residual R A) = q R A := by simp [mass, q]
    rw [← hneg, he]
    refine (mass_tri S.state.isHermitian S.minus.isHermitian _).trans ?_
    linarith [mul_le_mul_of_nonneg_left S.purity_le (sq_nonneg (1-bias A))]

theorem endpoint (h : r A = 0) : q R A = 0 ∧ y R A = 0 := by
  have hq : 0 ≤ q R A := mass_nonneg _
  have ht := S.q_le
  rw [h] at ht
  exact ⟨by linarith, by nlinarith [S.y_le]⟩

omit [LinearOrder I] in
theorem q_eval :
    q R A = mass A - 2*bias A*(R*A).trace.re + bias A^2 * mass R := by
  rw [q, residual, mass_diff S.state.isHermitian S.herm, trace_mul_comm]

omit [LinearOrder I] in
theorem y_eval : y R A = (R*A).trace.re - bias A * mass R := by
  simp only [y, residual, Matrix.mul_sub, Matrix.mul_smul, trace_sub, trace_smul,
    Complex.real_smul, ← mass_sq S.state.isHermitian, Complex.sub_re, Complex.re_ofReal_mul,
    Complex.ofReal_re]

omit S [LinearOrder I] in
theorem normalized (t : ℝ) (ht : 1+t*bias A ≠ 0) :
    post R A t = R + (t/(1+t*bias A)) • residual R A := by
  have he : R + t • A = (1+t*bias A) • R + t • residual R A := by
    rw [add_smul, one_smul, residual, smul_sub, smul_smul]
    abel
  rw [post, he, smul_add, inv_smul_smul₀ ht, smul_smul, div_eq_inv_mul]

omit [LinearOrder I] in
theorem post_change (t : ℝ) (ht : 1+t*bias A ≠ 0) :
    mass (post R A t) = mass R + change (bias A) (y R A) (q R A) t := by
  rw [normalized _ ht, mass_comb S.hermitian S.state.isHermitian, change, q, y, add_assoc]

end Split

end Monitored.Purity
