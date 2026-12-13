import Kpz.Profile.ScatterRLL

/-!
# Recovering spectator planes

Spectator charges commute with the elementary intertwiner. The affine
inverse of the spin symbol is therefore an exact test for a spectator
plane, with squared error of order 1/(rN).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.Scatter.Rectangle

variable {d ι X : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] {N B : ℝ} {l : RowLabel}
  (R : Rectangle ι d N l) {U : Matrix ι ι ℂ}

/-- The affine inverse of the classical generator, applied to the
quantum matrix. -/
def recovered : Matrix d d (Matrix ι ι ℂ) :=
  (l.r : ℂ)⁻¹ • R.Z + (1 / 2 : ℂ) • (1 : Matrix d d (Matrix ι ι ℂ))

lemma recovered_intertwines (h : Intertwines U R.Z R.Z) :
    Intertwines U R.recovered R.recovered :=
  (h.smul _).add ((Intertwines.one U).smul _)

lemma recovered_herm (i j : d) : (R.recovered i j)ᴴ = R.recovered j i := by
  simp only [recovered, Matrix.add_apply, Matrix.smul_apply, conjTranspose_add,
    conjTranspose_smul, R.quadratic.herm, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  have h₂ : conj (2 : ℂ) = 2 := by rw [← one_add_one_eq_two, map_add, map_one]
  by_cases h : i = j <;> simp [Matrix.one_apply, h, Ne.symm, h₂]

lemma recovered_residual (P : Plane d) (i j : d) (D : Matrix ι ι ℂ) :
    R.recovered i j * D - P.val i j • D =
      (l.r : ℂ)⁻¹ • (R.Z i j * D - spin l.r P i j • D) := by
  have h₀ := Complex.ofReal_ne_zero.mpr l.positive.ne'
  rw [recovered, Matrix.add_apply, scalar_entry, Matrix.smul_apply, Matrix.add_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, spin_entry, smul_sub, smul_smul,
    ← mul_assoc, inv_mul_cancel₀ h₀, one_mul, sub_smul]
  abel

variable [TopologicalSpace X] [MeasurableSpace X] {μ : MeasureTheory.Measure X}
  {C : Coherent ι X μ} {x : X} {P : Plane d}

lemma recovered_error (hN : 0 < N) (hNr : 1 ≤ N * l.r) (hB : 0 ≤ B)
    (hr : 1 ≤ B * l.r) (he : R.moment C x P) (i j : d) :
    hn (R.recovered i j * C.proj x - P.val i j • C.proj x) ≤ rowBound d * Real.sqrt (B / N) := by
  have hd := zero_le_one.trans (rowBound_one d)
  have h₀ := l.positive
  apply (pow_le_pow_iff_left₀ (hn_nonneg _) (by positivity) two_ne_zero).mp
  rw [R.recovered_residual, hn_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos h₀, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ l.r⁻¹ ^ 2 * (rowBound d ^ 2 * (l.r / N)) :=
      mul_le_mul_of_nonneg_left (R.error_sq hN hNr he i j) (sq_nonneg _)
    _ = rowBound d ^ 2 * (1 / l.r / N) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ((div_le_iff₀ h₀).mpr hr) hN.le) (sq_nonneg _)

lemma recovered_approx (hN : 0 < N) (hNr : 1 ≤ N * l.r) (hB : 0 ≤ B)
    (hr : 1 ≤ B * l.r) (he : R.moment C x P) :
    ApproxMatrix (C.proj x) R.recovered P.val (rowBound d * Real.sqrt (B / N)) := by
  intro i j
  have hd : conj (P.val i j) = P.val j i := by
    have hp : P.valᴴ = P.val := P.property.isSelfAdjoint
    simpa using congrArg (fun W => W j i) hp
  refine ⟨R.recovered_error hN hNr hB hr he i j, ?_⟩
  rw [R.recovered_herm, hd]
  exact R.recovered_error hN hNr hB hr he j i

end Kpz.Profile.Scatter.Rectangle
