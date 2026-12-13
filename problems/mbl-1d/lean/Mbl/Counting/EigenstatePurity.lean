module

public import Mbl.Counting.Eigenstate
public import Mbl.Localization.Entanglement.Purity

/-!
# Reduced purity and return of the left charge

For a positive matrix that is block diagonal in the charge, each
block contributes at most its squared trace to the purity. Applied to
a reduced eigenstate, this bounds the purity by the sum of squares
of its probabilities for the left charge.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Matrix Finset Mbl.TraceBasis Mbl.Memory Mbl.Localization.Entanglement
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

variable {L R I : Type*} [Fintype L] [DecidableEq L] [Fintype I]
    {P : I → Matrix L L ℂ} {ρ : Matrix L L ℂ}

private lemma trace_square_le (hρ : ρ.PosSemidef) :
    (trace (ρ * ρ)).re ≤ (trace ρ).re ^ 2 := by
  obtain ⟨X,hx⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  have h := purity_le_mass X
  rw [purity, frobSq_eq, frobSq_eq X, ← star_eq_conjTranspose X, ← hx, hρ.isHermitian.eq] at h
  exact h

/-- Purity of any positive matrix block diagonal in a projective
partition. No normalization or restriction on sector ranks is needed. -/
theorem block_purity (hp : Projective P) (hρ : ρ.PosSemidef)
    (hc : ∀ m, Commute (P m) ρ) :
    (trace (ρ * ρ)).re ≤ ∑ m, (trace (P m * ρ)).re ^ 2 := by
  have hi (m : I) : P m * ρ * P m = P m * ρ := by
    rw [mul_assoc, ← (hc m).eq, ← mul_assoc, hp.idempotent]
  have hb (m : I) : (P m * ρ).PosSemidef := by
    simpa only [(hp.positive m).isHermitian.eq, hi] using
      hρ.conjTranspose_mul_mul_same (P m)
  have he (m : I) : (trace (P m * (ρ * ρ))).re ≤ (trace (P m * ρ)).re ^ 2 := by
    simpa only [← mul_assoc, hi] using trace_square_le (hb m)
  have h := sum_le_sum (s := univ) (fun m _ => he m)
  rw [← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, sum_projections hp, one_mul] at h
  exact h

variable [Fintype R] [DecidableEq R]
    {H U : Matrix (L × R) (L × R) ℂ} {E : L × R → ℝ} {T : ℝ}

/-- A projective measurement of the left subsystem acts as the identity on
the right, including when its measured eigenspaces are degenerate. -/
theorem projective_left (hp : Projective P) :
    Projective (fun m => P m ⊗ₖ (1 : Matrix R R ℂ)) := by
  refine ⟨Measurement.of_finite (fun m => (hp.positive m).kronecker PosSemidef.one) ?_, ?_, ?_⟩
  · have h : ∑ m, P m ⊗ₖ (1 : Matrix R R ℂ) = (∑ m, P m) ⊗ₖ (1 : Matrix R R ℂ) := by
      ext
      simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
    rw [h, sum_projections hp, one_kronecker_one]
  · intro i
    rw [← mul_kronecker_mul, hp.idempotent, one_mul]
  · intro i j hij
    rw [← mul_kronecker_mul, hp.orthogonal i j hij, zero_kronecker]

omit [DecidableEq L] in
lemma left_column (B : Matrix L L ℂ) (U : Matrix (L × R) (L × R) ℂ) (i : L × R) :
    column ((B ⊗ₖ (1 : Matrix R R ℂ)) * U) i = B * column U i := by
  ext
  simp [column, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

omit [Fintype I] [DecidableEq L] in
theorem sectorProb_left (P : I → Matrix L L ℂ) (U : Matrix (L × R) (L × R) ℂ)
    (i : L × R) (m : I) :
    sectorProb (fun m => P m ⊗ₖ (1 : Matrix R R ℂ)) U i m =
      (trace (P m * (column U i * (column U i)ᴴ))).re := by
  have he (l : L) (r : R) :
      ((P m ⊗ₖ (1 : Matrix R R ℂ)) * U) (l,r) i = (P m * column U i) l r :=
    congrArg (fun X => X l r) (left_column (P m) U i)
  rw [sectorProb, Mbl.LateTime.expectation, coords, star_eq_conjTranspose, mul_assoc,
    Matrix.mul_apply, Fintype.sum_prod_type, ← Matrix.mul_assoc (P m), trace]
  simp only [he, diag_apply, Matrix.mul_apply, conjTranspose_apply, column, of_apply]
  congr 1
  refine sum_congr rfl fun l _ => sum_congr rfl fun r _ => ?_
  rw [mul_comm]

theorem eigenstate_purity (hp : Projective P) (U : Matrix (L × R) (L × R) ℂ)
    (i : L × R) (hc : ∀ m, Commute (P m) (column U i * (column U i)ᴴ)) :
    purity (column U i) ≤ ∑ m, sectorProb (fun m => P m ⊗ₖ (1 : Matrix R R ℂ)) U i m ^ 2 := by
  simp_rw [sectorProb_left]
  have hρ := posSemidef_self_mul_conjTranspose (column U i)
  rw [purity_left, frobSq_eq, hρ.isHermitian.eq]
  exact block_purity hp hρ hc

/-- The mean reduced purity lower bounds the probability of unchanged
left charge in every triangular time window. -/
theorem purity_return (hH : H.IsHermitian) (hp : Projective P)
    (hU : U ∈ unitary (Matrix (L × R) (L × R) ℂ)) (hE : coords U H = realDiag E) (hT : 0 < T)
    (hc : ∀ i m, Commute (P m) (column U i * (column U i)ᴴ)) :
    (∑ i, purity (column U i)) / (Fintype.card (L × R) : ℝ) ≤
      triangular (returnProb (fun m => P m ⊗ₖ (1 : Matrix R R ℂ)) H) T :=
  (div_le_div_of_nonneg_right (sum_le_sum fun i _ => eigenstate_purity hp U i (hc i))
    (by positivity)).trans (eigenstate_return hH (projective_left hp) hU hE hT)

end Mbl.Counting
