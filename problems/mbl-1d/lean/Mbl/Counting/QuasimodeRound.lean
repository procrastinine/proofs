module

public import Mbl.Counting.QuasimodeForward
public import Mbl.TraceBasis.BlockPolar
public import Mbl.TraceBasis.Rounding

/-!
# Rounding within spectral subspaces

Compressing a measurement to one subspace gives another positive
measurement. The polar basis controls the square roots of the column probabilities.
We assemble the resulting bases without mixing the subspaces, whose
dimensions can all differ.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Matrix Finset Mbl.TraceBasis Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K I J : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {A : I → Matrix K K ℂ}

omit [Fintype I] in
private lemma square_trace (h : Measurement A) (j : I) :
    (trace (A j * A j)).re = ∑ i, ∑ l, Complex.normSq (A j i l) := by
  have he (i l : K) : A j l i = star (A j i l) :=
    ((h.positive j).isHermitian.apply l i).symm
  rw [trace, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [he i l, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- Selecting the heaviest scaled eigenvectors before polar rounding
retains at least the sum of squares of all the original weights. -/
private theorem round_column_success (h : Measurement A) :
    ∃ (Y : Matrix K K ℂ) (f : K → I), Y ∈ unitary (Matrix K K ℂ) ∧
      ∑ i, (∑ m, ∑ j, Complex.normSq (A m i j)) ≤
        ∑ i, Real.sqrt (coords Y (A (f i)) i i).re := by
  obtain ⟨e,he⟩ := select_heavy K h.weight h.weight_nonneg h.weight_le_one h.total_weight
  obtain ⟨Y,hY,hb⟩ := h.column_success e
  refine ⟨Y,fun i => (e i).1,hY,?_⟩
  rw [tsum_fintype, Fintype.sum_prod_type] at he
  simp_rw [← h.trace_squares, square_trace h] at he
  rw [sum_comm]
  exact he.trans (sum_le_sum fun i _ => Real.le_sqrt_of_sq_le (hb i))

variable [DecidableEq J]

/-- The squared matrix entries in row i that stay inside its bin. -/
def kept (A : I → Matrix K K ℂ) (k : K → J) (i : K) : ℝ :=
  ∑ m, ∑ j, if k j = k i then Complex.normSq (A m i j) else 0

def keptMass (A : I → Matrix K K ℂ) (k : K → J) : ℝ :=
  (∑ i, kept A k i) / (Fintype.card K : ℝ)

private def restriction (k : K → J) (a : J) (X : Matrix K K ℂ) :=
  X.submatrix ((↑) : {i // k i = a} → K) ((↑) : {i // k i = a} → K)

omit [Fintype K] [DecidableEq J] in
private theorem restricted (h : Measurement A) (k : K → J) (a : J) :
    Measurement (fun m => restriction k a (A m)) := by
  refine Measurement.of_finite (fun m => (h.positive m).submatrix _) ?_
  have ht : ∑ m, A m = 1 := (hasSum_fintype A).unique h.total
  have he : ∑ m, restriction k a (A m) = restriction k a (∑ m, A m) := by
    ext
    simp only [restriction, submatrix_apply, Matrix.sum_apply]
  rw [he, ht, restriction, submatrix_one _ Subtype.val_injective]

omit [DecidableEq K] in
private theorem kept_restriction (A : I → Matrix K K ℂ) (k : K → J) (a : J)
    (i : {i // k i = a}) :
    kept A k i = ∑ m, ∑ j, Complex.normSq (restriction k a (A m) i j) := by
  unfold kept
  refine sum_congr rfl fun m _ => ?_
  rw [i.prop, ← sum_filter, Finset.sum_subtype _ (p := fun j => k j = a) (by simp)]
  rfl

omit [DecidableEq K] in
private theorem assembled_coords {k : K → J}
    (Y : ∀ a, Matrix {i // k i = a} {i // k i = a} ℂ)
    (X : Matrix K K ℂ) (a : J) (i : {i // k i = a}) :
    coords (assemble k Y) X i i = coords (Y a) (restriction k a X) i i := by
  have he : restriction k a (X * assemble k Y) = restriction k a X * Y a := by
    ext j l
    rw [restriction, submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
    symm
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro b hb
      have hn : k b ≠ k l := fun hh => hb ⟨⟨b, hh.trans l.prop⟩, rfl⟩
      rw [assemble_preserves Y _ _ hn, mul_zero]
    · intro b
      rw [assemble_apply Y b.prop l.prop]
      rfl
  rw [coords, mul_assoc, assemble_overlap Y _ i.prop i.prop]
  change (star (Y a) * restriction k a (X * assemble k Y)) i i = _
  rw [he, coords, mul_assoc]

variable [Fintype J]

/-- One unitary simultaneously rounds every compressed measurement.
Summing the square roots first preserves the full weight available on
the diagonal blocks. -/
theorem round_blocks_sqrt (h : Measurement A) (k : K → J) :
    ∃ (Y : Matrix K K ℂ) (f : K → I), Y ∈ unitary (Matrix K K ℂ) ∧ Preserves k Y ∧
      ∑ i, kept A k i ≤ ∑ i, Real.sqrt (coords Y (A (f i)) i i).re := by
  choose Y l hY hb using fun a => round_column_success (restricted h k a)
  let f (i : K) := l (k i) ⟨i,rfl⟩
  have hf (a : J) (i : {i // k i = a}) : f i = l a i := by
    obtain ⟨i,rfl⟩ := i
    rfl
  refine ⟨assemble k Y, f, assemble_unitary Y hY, assemble_preserves Y, ?_⟩
  rw [← Fintype.sum_fiberwise k (kept A k),
    ← Fintype.sum_fiberwise k (fun i => Real.sqrt (coords (assemble k Y) (A (f i)) i i).re)]
  refine sum_le_sum fun a _ => ?_
  simp_rw [hf a, assembled_coords Y _ a, kept_restriction A k a]
  exact hb a

/-- The total loss is at most twice the sum of the trace defects. -/
theorem round_blocks (h : Measurement A) (k : K → J) :
    ∃ (Y : Matrix K K ℂ) (f : K → I), Y ∈ unitary (Matrix K K ℂ) ∧ Preserves k Y ∧
      ∑ i, (1 - (coords Y (A (f i)) i i).re) ≤ 2 * ∑ i, (1 - kept A k i) := by
  obtain ⟨Y,f,hY,hk,hl⟩ := round_blocks_sqrt h k
  refine ⟨Y,f,hY,hk,?_⟩
  have hx (i : K) : 2 * Real.sqrt (coords Y (A (f i)) i i).re ≤
      1 + (coords Y (A (f i)) i i).re := by
    have ht : 0 ≤ (coords Y (A (f i)) i i).re :=
      (Complex.nonneg_iff.mp ((h.positive (f i)).conjTranspose_mul_mul_same Y).diag_nonneg).1
    nlinarith [Real.sq_sqrt ht, sq_nonneg (1 - Real.sqrt (coords Y (A (f i)) i i).re)]
  have hb := sum_le_sum (s := univ) fun i _ => hx i
  rw [← Finset.mul_sum, sum_add_distrib] at hb
  rw [sum_sub_distrib, sum_sub_distrib]
  linarith

end Mbl.Counting
