module

public import Mbl.TraceBasis.Completion

/-!
# Unitary rounding of a contraction

For a square matrix X with XX* ≤ 1 there is a unitary W such that
X*X ≤ W*X. In particular the real overlap of each column of W with
the corresponding column of X is at least the squared norm of that
column of X. This column estimate will avoid averaging errors over the
outcomes of a measurement.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory
open scoped ComplexOrder MatrixOrder

variable {K : Type*} [Fintype K] [DecidableEq K]
    {A B X : Matrix K K ℂ}

omit [Fintype K] [DecidableEq K] in
lemma diagonal_le (h : A ≤ B) (i : K) : (A i i).re ≤ (B i i).re := by
  have he := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp h).diag_nonneg (i := i))).1
  simpa only [Matrix.sub_apply, Complex.sub_re, sub_nonneg] using he

omit [DecidableEq K] in
lemma coords_mono (U : Matrix K K ℂ) (h : A ≤ B) : coords U A ≤ coords U B := by
  rw [Matrix.le_iff, ← coords_sub, coords, star_eq_conjTranspose]
  exact (Matrix.le_iff.mp h).conjTranspose_mul_mul_same U

omit [Fintype K] in
lemma realDiag_mono {d e : K → ℝ} (h : ∀ i, d i ≤ e i) : realDiag d ≤ realDiag e := by
  rw [Matrix.le_iff, realDiag, realDiag, diagonal_sub]
  refine PosSemidef.diagonal fun i => ?_
  simp [h i]

lemma singular_bound {Y : Matrix K K ℂ} {d : K → ℝ}
    (h : Y * star Y ≤ 1) (hg : star Y * Y = realDiag d) (i : K) : d i ≤ 1 := by
  have hh := coords_mono Y h
  have he : coords Y (Y * star Y) = realDiag d * realDiag d := by
    rw [coords, ← hg]
    simp only [Matrix.mul_assoc]
  rw [he, coords, mul_one, hg] at hh
  have hl := diagonal_le hh i
  simp only [realDiag, Matrix.diagonal_mul, diagonal_apply_eq, ← Complex.ofReal_mul,
    Complex.ofReal_re] at hl
  nlinarith

/-- The polar unitary of a contraction can be chosen even if the
contraction has a nontrivial kernel. -/
theorem polar (h : X * star X ≤ 1) :
    ∃ W ∈ unitary (Matrix K K ℂ), star X * X ≤ star W * X := by
  have hg : (star X * X).PosSemidef := posSemidef_conjTranspose_mul_self X
  let V : Matrix K K ℂ := hg.isHermitian.eigenvectorUnitary
  let d := hg.isHermitian.eigenvalues
  have hv : V ∈ unitary (Matrix K K ℂ) := hg.isHermitian.eigenvectorUnitary.property
  have hd : ∀ i, 0 ≤ d i := hg.eigenvalues_nonneg
  have he : star (X * V) * (X * V) = realDiag d := by
    rw [star_mul]
    have hc : coords V (star X * X) = realDiag d := coords_spectral hg.isHermitian
    simpa only [coords, Matrix.mul_assoc] using hc
  have hle : X * V * star (X * V) ≤ 1 := by
    rw [star_mul, ← Matrix.mul_assoc, Matrix.mul_assoc X, (Unitary.mem_iff.mp hv).2, mul_one]
    exact h
  have hs (i : K) : d i ≤ Real.sqrt (d i) :=
    (Real.le_sqrt (hd i) (hd i)).mpr (by nlinarith [singular_bound hle he i, hd i])
  obtain ⟨U, hu, hy⟩ := complete_columns (X * V) d hd he
  let W := U * star V
  have hw : W ∈ unitary (Matrix K K ℂ) :=
    (unitary _).mul_mem hu (Unitary.star_mem hv)
  have hwv : W * V = U := by rw [show W = U * star V from rfl, Matrix.mul_assoc,
    (Unitary.mem_iff.mp hv).1, mul_one]
  have h1 : coords V (star X * X) = realDiag d := coords_spectral hg.isHermitian
  have h2 : coords V (star W * X) = realDiag (Real.sqrt ∘ d) := by
    calc
      _ = star (W * V) * (X * V) := by simp only [coords, star_mul, Matrix.mul_assoc]
      _ = _ := by rw [hwv, hy, ← Matrix.mul_assoc, (Unitary.mem_iff.mp hu).1, one_mul]
  refine ⟨W, hw, ?_⟩
  have hh : coords V (star X * X) ≤ coords V (star W * X) := by
    rw [h1, h2]
    exact realDiag_mono hs
  simpa only [coords_inv hv] using coords_mono (star V) hh

/-- Columnwise version of unitary polar rounding. -/
theorem polar_columns (h : X * star X ≤ 1) :
    ∃ W ∈ unitary (Matrix K K ℂ),
      ∀ i, ((star X * X) i i).re ≤ ((star W * X) i i).re := by
  obtain ⟨W, hw, he⟩ := polar h
  exact ⟨W, hw, diagonal_le he⟩

end Mbl.TraceBasis
