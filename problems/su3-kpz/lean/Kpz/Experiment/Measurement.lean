import Kpz.CurrentBound.SiteTrace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The two projective measurements in a tracial state, in a charge eigenbasis. -/
noncomputable section
open Matrix Finset MeasureTheory
open scoped ComplexConjugate
namespace Kpz.Experiment

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Joint weight of an initial eigenvector label x and a final label y. -/
def twoWeight (V : Matrix ι ι ℂ) (x y : ι) : ℝ :=
  Complex.normSq (V y x) / Fintype.card ι

theorem twoWeight_nonneg (V : Matrix ι ι ℂ) (x y : ι) : 0 ≤ twoWeight V x y :=
  div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)

private lemma normSq_col {V : Matrix ι ι ℂ} (hV : Vᴴ * V = 1) (x : ι) :
    ∑ y, Complex.normSq (V y x) = 1 := by
  have h := congrArg (fun M : Matrix ι ι ℂ => (M x x).re) hV
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, ← Complex.normSq_eq_conj_mul_self,
    Complex.re_sum] using h

private lemma normSq_row {V : Matrix ι ι ℂ} (hV : V * Vᴴ = 1) (y : ι) :
    ∑ x, Complex.normSq (V y x) = 1 := by
  have h := congrArg (fun M : Matrix ι ι ℂ => (M y y).re) hV
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.normSq_apply,
    Complex.re_sum] using h

theorem twoWeight_col {V : Matrix ι ι ℂ} (hV : Vᴴ * V = 1) (x : ι) :
    ∑ y, twoWeight V x y = (Fintype.card ι : ℝ)⁻¹ := by
  simp only [twoWeight, ← Finset.sum_div, normSq_col hV, one_div]

theorem twoWeight_row {V : Matrix ι ι ℂ} (hV : V * Vᴴ = 1) (y : ι) :
    ∑ x, twoWeight V x y = (Fintype.card ι : ℝ)⁻¹ := by
  simp only [twoWeight, ← Finset.sum_div, normSq_row hV, one_div]

/-- The law of initial minus final charge, including degenerate eigenspaces. -/
def twoLaw (V : Matrix ι ι ℂ) (Q : ι → ℝ) : Measure ℝ :=
  ∑ p : ι × ι, ENNReal.ofReal (twoWeight V p.1 p.2) • Measure.dirac (Q p.1 - Q p.2)

theorem twoLaw_prob {V : Matrix ι ι ℂ} (hV : Vᴴ * V = 1) (Q : ι → ℝ) :
    IsProbabilityMeasure (twoLaw V Q) := by
  constructor
  simp only [twoLaw, Measure.finsetSum_apply, MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => twoWeight_nonneg V p.1 p.2)]
  simp [Fintype.sum_prod_type, twoWeight_col hV, Fintype.card_ne_zero]

theorem integral_twoLaw {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (V : Matrix ι ι ℂ) (Q : ι → ℝ) (f : ℝ → E) :
    ∫ j, f j ∂twoLaw V Q = ∑ x, ∑ y, twoWeight V x y • f (Q x-Q y) := by
  unfold twoLaw
  rw [integral_finsetSum_measure]
  · simp [Fintype.sum_prod_type, integral_dirac, ENNReal.toReal_ofReal (twoWeight_nonneg ..)]
  · intro p _
    exact (integrable_dirac (by finiteness)).smul_measure (by finiteness)

theorem twoLaw_centered {V : Matrix ι ι ℂ} (hl : Vᴴ*V=1) (hr : V*Vᴴ=1) (Q : ι → ℝ) :
    ∫ j, j ∂twoLaw V Q = 0 := by
  rw [integral_twoLaw]
  simp only [smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, twoWeight_col hl, twoWeight_row hr]
  exact sub_self _

theorem trace_adjoint_mul_re (B : Matrix ι ι ℂ) :
    (Matrix.trace (Bᴴ*B)).re = ∑ x, ∑ y, Complex.normSq (B y x) := by
  simp [Matrix.trace, Matrix.mul_apply, ← Complex.normSq_eq_conj_mul_self, Complex.re_sum]

/-- Raw second moment equals the normalized Hilbert--Schmidt size of the unnormalized commutator. -/
theorem twoLaw_second (V : Matrix ι ι ℂ) (Q : ι → ℝ) :
    let A := Matrix.diagonal (fun x => (Q x : ℂ))
    let B := V*A-A*V
    ∫ j, j^2 ∂twoLaw V Q = (Matrix.trace (Bᴴ*B)).re / Fintype.card ι := by
  dsimp only
  rw [integral_twoLaw,trace_adjoint_mul_re]
  simp only [twoWeight,smul_eq_mul,Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_comm ((Q y : ℝ) : ℂ), ← mul_sub, ← Complex.ofReal_sub, Complex.normSq_mul]
  rw [Complex.normSq_ofReal]
  ring
end Kpz.Experiment
