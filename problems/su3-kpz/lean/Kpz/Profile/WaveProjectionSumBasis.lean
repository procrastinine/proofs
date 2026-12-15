module

public import Kpz.Profile.WaveSquareSynthesis
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Two eigenbases for the real trace pairing

A matrix Z has coordinates Uᴴ Z V when the bases on the left and
right are chosen separately. Left and right multiplication are then
diagonalized by the corresponding Hermitian matrices.
-/

@[expose] public section

noncomputable section

open Matrix NormedSpace
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.ProjectionSum

variable {n : ℕ}

def tr (A : Operator n) : ℝ := A.trace.re

def pairing (A B : Operator n) : ℝ := tr (Aᴴ * B)

def dot (z w : ℂ) : ℝ := z.re * w.re + z.im * w.im

lemma dot_self (z : ℂ) : dot z z = Complex.normSq z := by
  rw [dot,Complex.normSq_apply]

lemma dot_mul (z w : ℂ) (a : ℝ) : dot z (w*a) = a * dot z w := by
  simp [dot]
  ring

lemma tr_add (A B : Operator n) : tr (A+B) = tr A + tr B := by simp [tr]

lemma tr_sub (A B : Operator n) : tr (A-B) = tr A - tr B := by simp [tr]

lemma tr_smul (a : ℝ) (A : Operator n) : tr (a • A) = a * tr A := by simp [tr]

lemma tr_one : tr (1 : Operator n) = n := by simp [tr]

lemma pairing_add (A B D : Operator n) : pairing A (B+D) = pairing A B + pairing A D := by
  rw [pairing,mul_add,tr_add]
  rfl

lemma pairing_smul (a : ℝ) (A B : Operator n) : pairing A (a • B) = a * pairing A B := by
  rw [pairing,mul_smul_comm,tr_smul]
  rfl

lemma pairing_one (A : Operator n) : pairing 1 A = tr A := by simp [pairing]

variable {B X : Operator n} (hb : B.IsHermitian) (hx : X.IsHermitian)

def basis (hb : B.IsHermitian) : Operator n := hb.eigenvectorUnitary.val

lemma basis_H : (basis hb)ᴴ * basis hb = 1 := hb.eigenvectorUnitary.property.1

lemma basis_mul : basis hb * (basis hb)ᴴ = 1 := hb.eigenvectorUnitary.property.2

def coord (hb : B.IsHermitian) (hx : X.IsHermitian) (Z : Operator n) : Operator n :=
  (basis hb)ᴴ * Z * basis hx

lemma onto (Z : Operator n) :
    coord hb hx (basis hb * Z * (basis hx)ᴴ) = Z := by
  unfold coord
  rw [← mul_assoc,← mul_assoc,basis_H,one_mul,mul_assoc,basis_H,mul_one]

lemma pairing_coord (W Z : Operator n) :
    pairing (coord hb hx W) (coord hb hx Z) = pairing W Z := by
  unfold pairing coord tr
  simp only [Matrix.conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [mul_assoc]
  rw [← mul_assoc (basis hb),basis_mul,one_mul,trace_mul_cycle',
    mul_assoc Z,← mul_assoc (basis hx),basis_mul,one_mul,trace_mul_comm]

lemma pairing_entries (W Z : Operator n) :
    pairing W Z = ∑ i, ∑ j, dot (W i j) (Z i j) := by
  rw [pairing,tr,Matrix.trace,Complex.re_sum,Finset.sum_comm]
  simp [Matrix.mul_apply,Complex.re_sum,dot]

lemma pair_sum (W Z : Operator n) :
    pairing W Z = ∑ i, ∑ j, dot (coord hb hx W i j) (coord hb hx Z i j) := by
  rw [← pairing_coord hb hx W Z,pairing_entries]

lemma tr_sum (Z : Operator n) :
    tr Z = ∑ i, ∑ j, dot (coord hb hx 1 i j) (coord hb hx Z i j) := by
  rw [← pairing_one Z,pair_sum hb hx]

lemma coord_left (f : ℝ → ℝ) (Z : Operator n) (i j : Fin n) :
    coord hb hx (cfc f B * Z) i j =
      (f (hb.eigenvalues i) : ℂ) * coord hb hx Z i j := by
  rw [hb.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
  change coord hb hx (basis hb * Matrix.diagonal _ * (basis hb)ᴴ * Z) i j = _
  unfold coord
  rw [← mul_assoc,← mul_assoc,← mul_assoc,basis_H,one_mul]
  simp only [mul_assoc,diagonal_mul,Function.comp_apply]
  rfl

lemma coord_right (f : ℝ → ℝ) (Z : Operator n) (i j : Fin n) :
    coord hb hx (Z * cfc f X) i j =
      coord hb hx Z i j * (f (hx.eigenvalues j) : ℂ) := by
  rw [hx.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
  change coord hb hx (Z * (basis hx * Matrix.diagonal _ * (basis hx)ᴴ)) i j = _
  unfold coord
  rw [mul_assoc,mul_assoc,mul_assoc,basis_H,mul_one]
  simp only [← mul_assoc,mul_diagonal,Function.comp_apply]
  rfl

lemma coord_B (Z : Operator n) (i j : Fin n) :
    coord hb hx (B * Z) i j =
      (hb.eigenvalues i : ℂ) * coord hb hx Z i j := by
  simpa only [cfc_id ℝ B hb.isSelfAdjoint] using! coord_left hb hx id Z i j

lemma coord_X (Z : Operator n) (i j : Fin n) :
    coord hb hx (Z * X) i j =
      coord hb hx Z i j * (hx.eigenvalues j : ℂ) := by
  simpa only [cfc_id ℝ X hx.isSelfAdjoint] using! coord_right hb hx id Z i j

lemma overlap (i j : Fin n) :
    coord hb hx X i j = coord hb hx 1 i j * (hx.eigenvalues j : ℂ) := by
  simpa only [one_mul] using coord_X hb hx 1 i j

end Kpz.Profile.UniformColour.Certificate.Square.ProjectionSum
