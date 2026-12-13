import Kpz.Profile.ScatterRectangle
import Kpz.Profile.CoherentMatrix

/-!
# Uniform estimates on the quantum Lax factor

When a factor is evaluated at the lower root of another label its
operator size can grow with the rapidity separation. The vector error
is independent of that separation, since the entire rapidity term acts
by a scalar. The same estimate holds on the adjoint side.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.Scatter

variable {d ι X : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {N : ℝ} {l : RowLabel} {P : Plane d}

def factorSize (d : Type) [Fintype d] : ℝ := 2 + rowBound d

lemma lower_shift (a b : RowLabel) (ha : a.r ≤ 1) :
    ‖a.lower + (b.v : ℂ)‖ ≤ 2 * rootScale a b := by
  have he : a.lower + b.v = ((b.v - a.v : ℝ) : ℂ) - Complex.I * (a.r : ℂ) / 2 := by
    rw [RowLabel.lower, Complex.ofReal_sub]
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos a.positive, one_mul]
  have h : |b.v - a.v| ≤ rootScale a b := le_max_right _ _
  linarith [rootScale_one a b]

lemma own_shift (a b : RowLabel) (ha : a.r ≤ 1) :
    ‖a.lower + (a.v : ℂ)‖ ≤ 2 * rootScale a b := by
  have hh : rootScale a a = 1 := by simp [rootScale]
  have h := lower_shift a a ha
  rw [hh] at h
  linarith [rootScale_one a b]

lemma scalar_entry (c : ℂ) (i j : d) :
    (c • (1 : Matrix d d (Matrix ι ι ℂ))) i j =
      (c * (1 : Matrix d d ℂ) i j) • (1 : Matrix ι ι ℂ) := by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

namespace Rectangle

variable (R : Rectangle ι d N l)

/-- The operator-valued factor, scaled by N. -/
def factor (z : ℂ) : Matrix d d (Matrix ι ι ℂ) :=
  (z + (l.v : ℂ)) • (1 : Matrix d d (Matrix ι ι ℂ)) + Complex.I • R.Z

lemma factor_linear (z : ℂ) : R.factor z = z • (1 : Matrix d d (Matrix ι ι ℂ)) + R.factor 0 := by
  simp only [factor, zero_add, add_smul, add_assoc]

lemma spin_bound (hN : 1 ≤ N) (hr : l.r ≤ 1) (P : Plane d) (i j : d) :
    EntryBound (R.Z i j) (spin l.r P i j) (rowBound d) := by
  refine ⟨R.bounded hN hr _ _, ?_, ?_⟩
  · rw [R.quadratic.herm]
    exact R.bounded hN hr _ _
  · refine (spin_norm l.positive.le P i j).trans ?_
    unfold rowBound
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card d)]

lemma factor_bound {z : ℂ} {S : ℝ} (hs : 1 ≤ S)
    (hz : ‖z + (l.v : ℂ)‖ ≤ 2 * S) (hN : 1 ≤ N) (hr : l.r ≤ 1)
    (P : Plane d) (i j : d) :
    EntryBound (R.factor z i j) (l.factor P.val z i j) (S * factorSize d) := by
  rw [factor, factor_by_spin, Matrix.add_apply, scalar_entry, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply]
  have h := (EntryBound.identity (ι := ι)
    ((z + (l.v : ℂ)) * (1 : Matrix d d ℂ) i j)).add ((R.spin_bound hN hr P i j).smul Complex.I)
  apply h.mono
  have h₁ : ‖(1 : Matrix d d ℂ) i j‖ ≤ 1 := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [norm_mul, Complex.norm_I, one_mul, factorSize, mul_add]
  have h₂ := mul_le_of_le_one_right (norm_nonneg (z + (l.v : ℂ))) h₁
  have h₃ := le_mul_of_one_le_left (zero_le_one.trans (rowBound_one d)) hs
  linarith

variable [TopologicalSpace X] [MeasurableSpace X] {μ : MeasureTheory.Measure X}
  {C : Coherent ι X μ} {x : X}

lemma spin_approx (hN : 0 < N) (hNr : 1 ≤ N * l.r) (hr : l.r ≤ 1)
    (he : R.moment C x P) :
    ApproxMatrix (C.proj x) R.Z (spin l.r P) (rowError d N) := by
  intro i j
  have hd : conj (spin l.r P i j) = spin l.r P j i := by
    simpa using congrArg (fun W => W j i) (spin_herm l.r P).eq
  exact ⟨R.error hN hNr hr he i j, by rw [R.quadratic.herm, hd]; exact R.error hN hNr hr he j i⟩

lemma factor_approx (z : ℂ) (hN : 0 < N) (hNr : 1 ≤ N * l.r) (hr : l.r ≤ 1)
    (he : R.moment C x P) :
    ApproxMatrix (C.proj x) (R.factor z) (l.factor P.val z) (rowError d N) := by
  intro i j
  rw [factor, factor_by_spin, Matrix.add_apply, scalar_entry, Matrix.add_apply]
  have h := (ApproxEntry.scalar (C.proj x)
    ((z + (l.v : ℂ)) * (1 : Matrix d d ℂ) i j)).add
      ((R.spin_approx hN hNr hr he i j).smul Complex.I)
  rw [Complex.norm_I, one_mul, zero_add] at h
  exact h

end Rectangle
end Kpz.Profile.Scatter
