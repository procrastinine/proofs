import Gacs.CorrelationGram
import Gacs.CorrelationEntropy

/-!
# Weighted trace and the contribution of the spectral diagonal

If the density matrix is `A A†`, the Hilbert--Schmidt square of
`A† D A` can be expanded in the product basis. In the column basis
it bounds the sum of squares of the diagonal entries from below.
-/

noncomputable section
namespace Gacs.Correlation
open Matrix Finset
open scoped ComplexConjugate

variable {Z E : Type*} [Fintype Z] [Fintype E] [DecidableEq Z]

def weight (A : Matrix Z E ℂ) (e : E) (z : Z) := ‖A z e‖^2

def diagWeight (d : Z → ℝ) : Matrix Z Z ℂ := diagonal (fun z => (d z : ℂ))

def weighted (R : Matrix Z Z ℂ) (d : Z → ℝ) :=
  ∑ z, ∑ y, d z * d y * ‖R z y‖^2

omit [Fintype Z] in
theorem diag_self (d : Z → ℝ) : (diagWeight d)ᴴ = diagWeight d := by
  ext z y
  by_cases e : z = y
  · subst z; simp [diagWeight]
  · simp [diagWeight,e,Ne.symm e]

theorem diag_mul {J : Type*} (d : Z → ℝ) (R : Matrix Z J ℂ) (z : Z) (j : J) :
    (diagWeight d * R) z j = ↑(d z) * R z j := by
  rw [diagWeight,diagonal_mul]

omit [Fintype E] in
theorem diagonal_gram (A : Matrix Z E ℂ) (d : Z → ℝ) (e : E) :
    (Aᴴ * (diagWeight d * A)) e e = (overlap (weight A) d e : ℂ) := by
  rw [Matrix.mul_apply,overlap,Complex.ofReal_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [conjTranspose_apply,Complex.star_def,diag_mul,weight,
    Complex.ofReal_mul,Complex.sq_norm,← Complex.mul_conj]
  ring

omit [Fintype E] in
theorem weighted_trace {R : Matrix Z Z ℂ} (h : R.IsHermitian) (d : Z → ℝ) :
    ((diagWeight d * R) * (diagWeight d * R)).trace = (weighted R d : ℂ) := by
  simp only [weighted,Matrix.trace,Matrix.diag_apply,Complex.ofReal_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun y _ => ?_
  have he : R y z = conj (R z y) := by
    rw [← Complex.star_def,← conjTranspose_apply,h.eq]
  rw [diag_mul,diag_mul,he,Complex.ofReal_mul,Complex.ofReal_mul,Complex.sq_norm,
    ← Complex.mul_conj]
  ring

theorem trace_exchange (A : Matrix Z E ℂ) (d : Z → ℝ) :
    hs (Aᴴ * (diagWeight d * A)) = weighted (A * Aᴴ) d := by
  apply Complex.ofReal_injective
  let D := diagWeight d
  have ha : (Aᴴ * (D * A))ᴴ = Aᴴ * (D * A) := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,show Dᴴ = D from
      diag_self d,Matrix.mul_assoc]
  rw [← hs_trace,ha,← weighted_trace (isHermitian_mul_conjTranspose_self A) d]
  rw [Matrix.mul_assoc,trace_mul_comm]
  simp only [Matrix.mul_assoc,D]

theorem gram_bound (A : Matrix Z E ℂ) (d : Z → ℝ) :
    ∑ e, (overlap (weight A) d e)^2 ≤ weighted (A * Aᴴ) d := by
  rw [← trace_exchange]
  refine sum_le_sum fun e _ => ?_
  have he := single_le_sum (s := univ) (f := fun i => ‖(Aᴴ * (diagWeight d * A)) e i‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ e)
  rw [diagonal_gram,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  exact he

end Gacs.Correlation
