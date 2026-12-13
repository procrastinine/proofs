import Kpz.Profile.ScatterQuantum
import Kpz.Profile.ScatterCharge

/-!
# Dimension and separation constants

For widths at most one, all vector errors and all matrix tests are
bounded by one dimension-dependent constant times the inverse minimum
width or separation. In particular, the root estimate loses no power
of the largest rapidity.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix

namespace Kpz.Profile.Scatter

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d] {N B : ℝ}

/-- Dimension and probe dependence of all local estimates. -/
def gateConstant (q : Matrix d d ℂ) : ℝ :=
  1 + rowBound d + probeWeight q +
    10 * (Fintype.card d : ℝ) ^ 2 * rowBound d ^ 2 +
    8 * (Fintype.card d : ℝ) ^ 4 * factorSize d ^ 2 * rowBound d ^ 2

lemma gateConstant_bounds (q : Matrix d d ℂ) :
    let D := gateConstant q
    let m := (Fintype.card d : ℝ)
    1 ≤ D ∧ rowBound d ≤ D ∧ probeWeight q ≤ D ∧
      2 * m ^ 2 * rowBound d ^ 2 ≤ D ∧ 8 * m ^ 2 * rowBound d ^ 2 ≤ D ∧
      8 * m ^ 4 * factorSize d ^ 2 * rowBound d ^ 2 ≤ D := by
  have h₁ := rowBound_one d
  have h₂ := probeWeight_nonneg q
  have h₃ : 0 ≤ (Fintype.card d : ℝ) ^ 2 * rowBound d ^ 2 := by positivity
  have h₄ : 0 ≤ (Fintype.card d : ℝ) ^ 4 * factorSize d ^ 2 * rowBound d ^ 2 := by positivity
  dsimp only [gateConstant]
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma gateConstant_one (q : Matrix d d ℂ) : 1 ≤ gateConstant q := (gateConstant_bounds q).1

lemma gateConstant_mul (q : Matrix d d ℂ) (hB : 1 ≤ B) :
    B ≤ gateConstant q * B ∧ gateConstant q ≤ gateConstant q * B :=
  ⟨le_mul_of_one_le_left (zero_le_one.trans hB) (gateConstant_one q),
    le_mul_of_one_le_right (zero_le_one.trans (gateConstant_one q)) hB⟩

lemma spectator_cost (q : Matrix d d ℂ) (hB : 1 ≤ B) (hN : 0 < N) :
    2 * ((Fintype.card d : ℝ) ^ 2 * (rowBound d * Real.sqrt (B / N)) ^ 2) ≤
      gateConstant q * B / N := by
  have h₀ := zero_le_one.trans hB
  have h := (gateConstant_bounds q).2.2.2.1
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact le_trans (le_of_eq (by ring))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h h₀) hN.le)

lemma slope_cost (q : Matrix d d ℂ) (hB : 1 ≤ B) (hN : 0 < N) :
    2 * ((Fintype.card d : ℝ) ^ 2 * (rowError d N + rowError d N) ^ 2) ≤
      gateConstant q * B / N := by
  have h := (gateConstant_bounds q).2.2.2.2.1.trans (gateConstant_mul q hB).2
  rw [← two_mul, mul_pow, rowError_sq d hN.le]
  exact le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right h hN.le)

lemma root_cost (q : Matrix d d ℂ) (hB : 1 ≤ B) (hN : 0 < N) (S : ℝ) :
    2 * ((Fintype.card d : ℝ) ^ 2 *
      ((Fintype.card d : ℝ) * (2 * (S * factorSize d) * rowError d N)) ^ 2) ≤
      S ^ 2 * (gateConstant q * B / N) := by
  have h := (gateConstant_bounds q).2.2.2.2.2.trans (gateConstant_mul q hB).2
  rw [mul_pow, mul_pow (2 * _), rowError_sq d hN.le]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hN.le) (sq_nonneg S))

end Kpz.Profile.Scatter
