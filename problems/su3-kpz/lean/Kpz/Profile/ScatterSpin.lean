import Kpz.Profile.CoherentColumn
import Kpz.Profile.ScatterCircle

/-!
# Exact coherent variance of a rectangular spin

A generator with eigenvalues ±(t+a)/2 and mean t(P−1/2)+a/2 is compared
with r(P−1/2). In each column, its error splits into a scalar rounding
term and the expectation of the complementary projection. In the
application t is the rounded width divided by N and a is the height
divided by N.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.Scatter

variable {d ι X : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Centered fundamental matrix of a plane. -/
def spin (r : ℝ) (P : Plane d) : Matrix d d ℂ :=
  (r : ℂ) • (P.val - (1 / 2 : ℂ) • (1 : Matrix d d ℂ))

/-- First moment including the finite height shift. -/
def spinMean (t a : ℝ) (P : Plane d) : Matrix d d ℂ :=
  spin t P + ((a / 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ)

lemma spin_herm (r : ℝ) (P : Plane d) : (spin r P).IsHermitian := by
  show (spin r P)ᴴ = _
  simp [spin, show P.valᴴ = P.val from P.property.isSelfAdjoint]

lemma spin_mul (r t : ℝ) (P : Plane d) :
    spin r P * spin t P = ((r * t / 4 : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
  simp only [spin, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    P.property.isIdempotentElem.eq, Matrix.mul_one, Matrix.one_mul]
  push_cast
  module

lemma spin_mul_mean (r t a : ℝ) (P : Plane d) :
    spin r P * spinMean t a P =
      ((r * t / 4 : ℝ) : ℂ) • (1 : Matrix d d ℂ) + ((a / 2 : ℝ) : ℂ) • spin r P := by
  rw [spinMean, Matrix.mul_add, spin_mul, Matrix.mul_smul, Matrix.mul_one]

lemma spin_diagonal (r : ℝ) (P : Plane d) (j : d) :
    (spin r P j j).re = r * ((P.val j j).re - 1 / 2) := by
  simp [spin, Complex.mul_re]

lemma spin_entry (r : ℝ) (P : Plane d) (i j : d) :
    spin r P i j = (r : ℂ) * (P.val i j - (1 / 2 : ℂ) * (1 : Matrix d d ℂ) i j) := rfl

lemma spin_norm {r : ℝ} (hr : 0 ≤ r) (P : Plane d) (i j : d) : ‖spin r P i j‖ ≤ 2 * r := by
  have h : ‖(1 : Matrix d d ℂ) i j‖ ≤ 1 := by
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [spin_entry, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ hr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
  linarith [plane_entry_le P i j]

lemma factor_by_spin (l : RowLabel) (P : Plane d) (z : ℂ) :
    l.factor P.val z = (z + (l.v : ℂ)) • (1 : Matrix d d ℂ) + Complex.I • spin l.r P := by
  rw [RowLabel.factor, RowLabel.root_gap, RowLabel.upper, spin]
  module

variable [TopologicalSpace X] [MeasurableSpace X] {μ : MeasureTheory.Measure X}
  {C : Coherent ι X μ} {Z : Matrix d d (Matrix ι ι ℂ)} {x : X} {t a : ℝ} {P : Plane d}

/-- A column-wise identity valid pointwise, before averaging. -/
theorem spin_variance (h : TwoPoint Z ((t + a) / 2))
    (he : C.expectation Z x = spinMean t a P) (r : ℝ) (j : d) :
    (∑ i, hn (Z i j * C.proj x - spin r P i j • C.proj x) ^ 2) =
      ((t + a - r) / 2) ^ 2 + a * r * (1 - (P.val j j).re) := by
  rw [C.column_error h (spin_herm r P), he, spin_mul_mean, spin_mul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, spin_diagonal]
  ring

end Kpz.Profile.Scatter
