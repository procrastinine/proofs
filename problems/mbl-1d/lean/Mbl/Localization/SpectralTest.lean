module

public import Mbl.Memory.Spectrum
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# A polynomial test for separation by a fixed observable

To test simplicity, take the Gram determinant of the first N powers
of the Hamiltonian under the trace pairing. On a simple spectrum one
can also interpolate the diagonal of an observable in the energy
basis. Clearing denominators gives a polynomial matrix with eigenvalues
proportional to these expectations. A second Gram determinant therefore
tests whether one fixed observable separates every pair of eigenstates.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix Mbl.Memory
open Function (Injective)

namespace Generic

variable {K R : Type*} [Fintype K] [DecidableEq K] [CommRing R]

/-- Number the basis from zero to N−1 for indexing the powers of H. -/
def degree (i : K) : ℕ := (Fintype.equivFin K i).val

/-- Trace pairing on the first N powers, without complex conjugation. -/
def powersGram (H : Matrix K K R) : Matrix K K R :=
  Matrix.of fun i j => trace (H ^ degree i * H ^ degree j)

/-- Trace pairings with the observable D. -/
def moments (H D : Matrix K K R) (i : K) : R :=
  trace (H ^ degree i * D)

/-- Interpolate the expectations of D after clearing the Gram determinant. -/
def dephase (H D : Matrix K K R) : Matrix K K R :=
  ∑ j, ((powersGram H).adjugate *ᵥ moments H D) j • H ^ degree j

/-- Nonvanishing certifies simplicity of H and pairwise distinction
of the energy eigenstates by the observable D. -/
def separationTest (H D : Matrix K K R) : R :=
  (powersGram H).det * (powersGram (dephase H D)).det

/-- Matrix of powers of the energies, indexed by basis labels. -/
def evaluations (E : K → R) : Matrix K K R :=
  Matrix.of fun i j => E i ^ degree j

omit [DecidableEq K] in
lemma evaluations_apply (E : K → R) (i j : K) : evaluations E i j = E i ^ degree j := rfl

lemma evaluations_det [IsDomain R] (E : K → R) :
    (evaluations E).det ≠ 0 ↔ Injective E := by
  let e := Fintype.equivFin K
  have he : evaluations E = (vandermonde (E ∘ e.symm)).submatrix e e := by
    ext i j
    simp only [evaluations_apply, submatrix_apply, vandermonde_apply, Function.comp_apply,
      Equiv.symm_apply_apply]
    rfl
  rw [he, det_submatrix_equiv_self, det_vandermonde_ne_zero_iff]
  exact ⟨fun h i j hij => e.injective (h (by simpa using hij)), fun h => h.comp e.symm.injective⟩

lemma powersGram_diagonal (E : K → R) :
    powersGram (diagonal E) = (evaluations E)ᵀ * evaluations E := by
  ext i j
  simp only [powersGram, of_apply, diagonal_pow, diagonal_mul_diagonal, trace_diagonal,
    Pi.pow_apply, Matrix.mul_apply, transpose_apply, evaluations_apply]

lemma moments_diagonal (E : K → R) (D : Matrix K K R) :
    moments (diagonal E) D = (evaluations E)ᵀ *ᵥ D.diag := by
  ext i
  simp only [moments, diagonal_pow, trace, diag_apply, diagonal_mul, Pi.pow_apply, mulVec,
    dotProduct, transpose_apply, evaluations_apply]

lemma powersGram_diagonal_ne [IsDomain R] (E : K → R) :
    (powersGram (diagonal E)).det ≠ 0 ↔ Injective E := by
  rw [powersGram_diagonal, det_mul, det_transpose, mul_ne_zero_iff, and_self, evaluations_det]

lemma adjugate_sandwich (V : Matrix K K R) :
    V * (Vᵀ * V).adjugate * Vᵀ = (Vᵀ * V).det • (1 : Matrix K K R) := by
  rw [adjugate_mul_distrib, ← Matrix.mul_assoc V, mul_adjugate, smul_mul_assoc,
    one_mul, smul_mul_assoc, adjugate_mul, smul_smul, det_mul, det_transpose]

/-- Polynomial dephasing on a diagonal Hamiltonian. The identity holds
also at degeneracies where the Gram determinant vanishes. -/
lemma dephase_diagonal (E : K → R) (D : Matrix K K R) :
    dephase (diagonal E) D = diagonal ((powersGram (diagonal E)).det • D.diag) := by
  let w := (powersGram (diagonal E)).adjugate *ᵥ moments (diagonal E) D
  have hw : evaluations E *ᵥ w = (powersGram (diagonal E)).det • D.diag := by
    unfold w
    rw [powersGram_diagonal, moments_diagonal, mulVec_mulVec, mulVec_mulVec,
      adjugate_sandwich, smul_mulVec, one_mulVec]
  rw [← hw]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [dephase, Matrix.sum_apply, Matrix.smul_apply, diagonal_pow, diagonal_apply_eq,
      Pi.pow_apply, smul_eq_mul, mulVec, dotProduct, evaluations_apply, w, mul_comm]
  · simp [dephase, Matrix.sum_apply, diagonal_pow, diagonal_apply_ne _ hij]

lemma diagonal_test [IsDomain R] (E : K → R) (D : Matrix K K R) :
    separationTest (diagonal E) D ≠ 0 ↔ Injective E ∧ Injective D.diag := by
  rw [separationTest, dephase_diagonal, mul_ne_zero_iff, powersGram_diagonal_ne,
    powersGram_diagonal_ne]
  refine and_congr_right fun h => ?_
  have hn := (powersGram_diagonal_ne E).mpr h
  exact ⟨fun hin i j hij => hin (by simp only [Pi.smul_apply, hij]), fun hin i j hij =>
    hin (mul_left_cancel₀ hn hij)⟩

variable {H U : Matrix K K ℂ} {E : K → ℂ}

lemma coords_pow (hU : U ∈ unitary (Matrix K K ℂ)) (H : Matrix K K ℂ) (n : ℕ) :
    coords U (H ^ n) = coords U H ^ n := by
  induction n with
  | zero => simp [coords_one hU]
  | succ n ih => rw [pow_succ, coords_mul hU, ih, pow_succ]

lemma powersGram_coords (hU : U ∈ unitary (Matrix K K ℂ)) (H : Matrix K K ℂ) :
    powersGram (coords U H) = powersGram H := by
  ext i j
  simp only [powersGram, of_apply, ← coords_pow hU, ← coords_mul hU, coords_trace hU]

lemma moments_coords (hU : U ∈ unitary (Matrix K K ℂ)) (H D : Matrix K K ℂ) :
    moments (coords U H) (coords U D) = moments H D := by
  ext i
  simp only [moments, ← coords_pow hU, ← coords_mul hU, coords_trace hU]

lemma dephase_coords (hU : U ∈ unitary (Matrix K K ℂ)) (H D : Matrix K K ℂ) :
    dephase (coords U H) (coords U D) = coords U (dephase H D) := by
  simp only [dephase, powersGram_coords hU, moments_coords hU, ← coords_pow hU]
  simp only [coords, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

/-- Characterization in any orthonormal eigenbasis. -/
theorem spectral_test (hU : U ∈ unitary (Matrix K K ℂ)) (hE : coords U H = diagonal E)
    (D : Matrix K K ℂ) :
    separationTest H D ≠ 0 ↔ Injective E ∧ Injective (coords U D).diag := by
  have h : separationTest (coords U H) (coords U D) = separationTest H D := by
    rw [separationTest, dephase_coords hU, powersGram_coords hU,
      powersGram_coords hU, separationTest]
  rw [← h, hE, diagonal_test]

end Generic

end Mbl.Localization
