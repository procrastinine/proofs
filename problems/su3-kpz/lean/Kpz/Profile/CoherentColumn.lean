import Kpz.Profile.CoherentTrace

/-!
# A column identity for a two-eigenvalue generator

The local coherent error follows from the first moment of the generator
and its scalar square. This computation avoids any independence
assumptions about the individual entries acting on a coherent line.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound
open scoped ComplexConjugate

namespace Kpz.Profile

variable {d ι X : Type} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- A Hermitian matrix of operators whose square is scalar. The two
indices of the outer matrix are the physical indices. -/
structure TwoPoint (Z : Matrix d d (Matrix ι ι ℂ)) (u : ℝ) : Prop where
  herm : ∀ i j, (Z i j)ᴴ = Z j i
  square : Z * Z = ((u : ℂ) ^ 2) • (1 : Matrix d d (Matrix ι ι ℂ))

variable {Z : Matrix d d (Matrix ι ι ℂ)} {u : ℝ}

lemma TwoPoint.column (h : TwoPoint Z u) (j : d) :
    ∑ i, (Z i j)ᴴ * Z i j = ((u : ℂ) ^ 2) • (1 : Matrix ι ι ℂ) := by
  simp_rw [h.herm]
  simpa only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq] using
    congrArg (fun W => W j j) h.square

lemma TwoPoint.energy (h : TwoPoint Z u) (j : d) (D : Matrix ι ι ℂ) :
    ∑ i, hn (Z i j * D) ^ 2 = u ^ 2 * hn D ^ 2 := by
  have he : (∑ i, (Z i j * D)ᴴ * (Z i j * D)) = ((u : ℂ) ^ 2) • (Dᴴ * D) := by
    simp only [conjTranspose_mul, Matrix.mul_assoc, ← Finset.mul_sum]
    simp_rw [← Matrix.mul_assoc (Z _ _)ᴴ, ← Finset.sum_mul, h.column j,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  simp_rw [hn_sq]
  rw [← Complex.re_sum, ← trace_sum, he, trace_smul, smul_eq_mul, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma TwoPoint.entry_bound (h : TwoPoint Z u) (hu : 0 ≤ u) (i j : d) (D : Matrix ι ι ℂ) :
    hn (Z i j * D) ≤ u * hn D := by
  apply (pow_le_pow_iff_left₀ (hn_nonneg _) (mul_nonneg hu (hn_nonneg _)) two_ne_zero).mp
  rw [mul_pow, ← h.energy j]
  exact Finset.single_le_sum (f := fun i => hn (Z i j * D) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

variable [TopologicalSpace X] [MeasurableSpace X] {μ : MeasureTheory.Measure X}
  (C : Coherent ι X μ)

lemma Coherent.vector_error_sq (A : Matrix ι ι ℂ) (z : ℂ) (x : X) :
    hn (A * C.proj x - z • C.proj x) ^ 2 = hn (A * C.proj x) ^ 2 -
      2 * (conj z * trace (C.proj x * A)).re + (conj z * z).re := by
  rw [hn_sub_sq, conjTranspose_smul, C.herm, Matrix.smul_mul, trace_smul, smul_eq_mul,
    ← Matrix.mul_assoc, trace_mul_cycle, C.idem, Complex.star_def,
    hn_smul, mul_pow, C.hn_proj_sq, mul_one, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-- Matrix-valued coherent expectation. -/
def Coherent.expectation (Z : Matrix d d (Matrix ι ι ℂ)) (x : X) : Matrix d d ℂ :=
  Matrix.of fun i j => trace (C.proj x * Z i j)

/-- A sum of squared errors in a fixed column. -/
theorem Coherent.column_error (h : TwoPoint Z u) {D : Matrix d d ℂ} (hD : D.IsHermitian)
    (x : X) (j : d) :
    (∑ i, hn (Z i j * C.proj x - D i j • C.proj x) ^ 2) =
      u ^ 2 - 2 * ((D * C.expectation Z x) j j).re + ((D * D) j j).re := by
  have hd (i : d) : conj (D i j) = D j i := by simpa using congrArg (fun W => W j i) hD.eq
  simp_rw [C.vector_error_sq, hd]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h.energy, C.hn_proj_sq, mul_one,
    ← Finset.mul_sum, ← Complex.re_sum, ← Complex.re_sum]
  simp only [Matrix.mul_apply, expectation, Matrix.of_apply]

end Kpz.Profile
