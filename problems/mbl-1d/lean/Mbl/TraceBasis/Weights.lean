module

public import Mbl.TraceBasis.Measurement
public import Mbl.TraceBasis.Selection

/-!
# Spectral weights of a measurement

List each effect's eigenvalues with multiplicities. This gives
a summable family in [0,1], whose total is the dimension of the
space. The normalized trace defect can be read from its second
moment. The argument does not require a finite set of outcomes.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory
open scoped ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K] {A : I → Matrix K K ℂ}

namespace Measurement

variable (h : Measurement A)

/-- Weights of the one-dimensional contributions to all effects. -/
def weight (p : I × K) : ℝ := (h.positive p.1).isHermitian.eigenvalues p.2

lemma weight_nonneg (p : I × K) : 0 ≤ h.weight p :=
  (h.positive p.1).eigenvalues_nonneg p.2

lemma weight_le_one (p : I × K) : h.weight p ≤ 1 := by
  have ha := (h.positive p.1).isHermitian
  have hb := coords_mono (ha.eigenvectorUnitary : Matrix K K ℂ) (h.le_one p.1)
  rw [coords_spectral ha, coords_one ha.eigenvectorUnitary.property] at hb
  simpa [weight, realDiag] using diagonal_le hb p.2

lemma trace_weights (i : I) :
    (trace (A i)).re = ∑ k, h.weight (i,k) := by
  rw [← coords_trace (h.positive i).isHermitian.eigenvectorUnitary.property,
    coords_spectral (h.positive i).isHermitian, realDiag, trace_diagonal, Complex.re_sum]
  simp [weight]

lemma trace_squares (i : I) :
    (trace (A i * A i)).re = ∑ k, h.weight (i,k) ^ 2 := by
  have ha := (h.positive i).isHermitian
  rw [← coords_trace ha.eigenvectorUnitary.property,
    coords_mul ha.eigenvectorUnitary.property, coords_spectral ha,
    realDiag, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
  simp only [weight, ← Complex.ofReal_mul, Complex.ofReal_re, sq]

lemma total_weight : HasSum h.weight (Fintype.card K : ℝ) := by
  have hs : HasSum (fun i => ∑' k, h.weight (i,k)) (Fintype.card K : ℝ) := by
    simpa only [tsum_fintype, ← h.trace_weights, trace_one, Complex.natCast_re]
      using Complex.hasSum_re h.total.matrix_trace
  have ht : Summable h.weight := (summable_prod_of_nonneg (f := h.weight)
    h.weight_nonneg).mpr ⟨fun i => (hasSum_fintype _).summable, hs.summable⟩
  have he := ht.tsum_prod.trans hs.tsum_eq
  exact he ▸ ht.hasSum

lemma total_sq : Summable (fun p => h.weight p ^ 2) :=
  summable_sq h.weight_nonneg h.weight_le_one h.total_weight.summable

/-- The identity for the unnormalized defect, including convergence. -/
theorem defect_sum :
    HasSum (fun i => (trace ((1 - A i) * A i)).re)
      ((Fintype.card K : ℝ) - ∑' p, h.weight p ^ 2) := by
  have hl : HasSum (fun i => (trace (A i)).re) (Fintype.card K : ℝ) := by
    simpa only [trace_one, Complex.natCast_re] using Complex.hasSum_re h.total.matrix_trace
  have hr : HasSum (fun i => (trace (A i * A i)).re) (∑' p, h.weight p ^ 2) :=
    h.total_sq.hasSum.prod_fiberwise fun i => by
      rw [h.trace_squares]
      exact hasSum_fintype _
  simpa only [sub_mul, one_mul, trace_sub, Complex.sub_re] using hl.sub hr

theorem loss_self : loss A A =
    ((Fintype.card K : ℝ) - ∑' p, h.weight p ^ 2) / (Fintype.card K : ℝ) := by
  rw [loss, h.defect_sum.tsum_eq]

end Measurement

end Mbl.TraceBasis
