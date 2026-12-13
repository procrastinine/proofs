import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! A two-point consequence of positive definiteness, before any spectral representation. -/

open scoped ComplexConjugate

namespace Kpz.Inputs

/-- Positive definiteness in the textbook sense: `Σ_{i,j} z_i \bar z_j φ(t_i - t_j)` is real
and nonnegative for all finite families. -/
def IsPosDef (φ : ℝ → ℂ) : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ) (t : Fin n → ℝ),
    0 ≤ (∑ i, ∑ j, z i * conj (z j) * φ (t i - t j)).re ∧
      (∑ i, ∑ j, z i * conj (z j) * φ (t i - t j)).im = 0


/-- Evaluating the quadratic form at two times bounds the real part of the correlation. -/
theorem IsPosDef.abs_re_le {φ : ℝ → ℂ} (h : IsPosDef φ) (t : ℝ) : |(φ t).re| ≤ (φ 0).re := by
  have ha := (h 2 ![1, 1] ![t, 0]).1
  have hb := (h 2 ![1, -1] ![t, 0]).1
  have hc := (h 2 ![1, Complex.I] ![t, 0]).2
  have hd := (h 2 ![1, -Complex.I] ![t, 0]).2
  simp [Fin.sum_univ_two, Complex.add_re, Complex.add_im, Complex.mul_im] at ha hb hc hd
  rw [abs_le]
  constructor <;> linarith

end Kpz.Inputs
