import Kpz.Profile.ScatterSymmetricRegister

/-!
# Polynomial comparison on symmetric-power lists

These bounds concern the normalized traces of the concrete Pieri
interchanges and sums of the symmetric-power generators. In dimension
two the line orbit is the only nontrivial Grassmannian. For higher
dimensions this gives the height-one family, with arbitrary lengths,
widths and separated rapidities.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Rows.Gate Kpz.Lax MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} [NeZero d]
  {s : α → RowLabel} {B N : ℝ} {L M : List α} {q : Matrix (Fin d) (Fin d) ℂ}
  {T : (α → Plane (Fin d)) → α → Plane (Fin d)}

lemma symmetricGates_block (d : ℕ) [NeZero d] (s : α → RowLabel) (hN : 0 < N)
    (hl : (L ++ M).Nodup) :
    ∀ i ∈ L, ∀ j ∈ M, QuantumExchange (symmetricRows d s N) i j (symmetricGates d s N i j).val := by
  intro i hi j hj
  apply symmetricGates_exchange d s hN
  rintro rfl
  exact (List.nodup_append.mp hl).2.2 i hi i hj rfl

lemma quantumMixed_div {ι : Type} [Fintype ι] [DecidableEq ι] (U A H : Matrix ι ι ℂ) (N : ℝ) :
    quantumMixed U ((N : ℂ)⁻¹ • A) ((N : ℂ)⁻¹ • H) =
      tauA (Uᴴ * A * U * H) / (N : ℂ) ^ 2 := by
  simp only [quantumMixed, Matrix.mul_smul, Matrix.smul_mul]
  rw [tauA_smul, tauA_smul]
  ring

/-- Mixed trace, with the full range of widths and no bound on absolute rapidities. -/
theorem symmetric_mixed (hd : 2 ≤ d) (hl : (L ++ M).Nodup)
    (hp : Reorders s (L ++ M) (M ++ L) T)
    (hB : 1 ≤ B) (hN : B ≤ N)
    (hu : ∀ i, (s i).r ≤ B) (hw : ∀ i, 1 ≤ B * (s i).r)
    (hg : ∀ i j, i ≠ j → 1 ≤ B * |(s j).v - (s i).v|)
    (hq : q.IsHermitian) (htr : trace q = 0) (hnorm : (trace (q * q)).re = d) :
    let U := blockUnitary (symmetricGates d s N) L M
    ‖tauA (Uᴴ * totalGenerator d s N q L * U * totalGenerator d s N q M) / (N : ℂ) ^ 2 -
      classicalMixed (lineLaws d) s q L M T‖ ≤
      dimensionConstant (Fin d) * (1 + (Fintype.card α : ℝ)) ^ 14 * B ^ 32 * N ^ (-(1 : ℝ) / 6) := by
  have h := long_mixed (symmetricGates d s N) (lineLaws_invariant d)
    (symmetricRows_moments hd) hl hp hB hN hu hw hg hq htr (by simpa using hnorm)
    (symmetricGates_block d s (zero_lt_one.trans_le (hB.trans hN)) hl)
  rw [symmetricRows_charge _ _ _ htr, symmetricRows_charge _ _ _ htr, quantumMixed_div] at h
  exact h

/-- Single trace for the same family of actual generators. -/
theorem symmetric_single (hd : 2 ≤ d) (hl : L.Nodup) (hB : 1 ≤ B) (hN : B ≤ N)
    (hu : ∀ i, (s i).r ≤ B) (hw : ∀ i, 1 ≤ B * (s i).r)
    (hg : ∀ i j, i ≠ j → 1 ≤ B * |(s j).v - (s i).v|)
    (hq : q.IsHermitian) (htr : trace q = 0) (hnorm : (trace (q * q)).re = d) :
    ‖tauA (totalGenerator d s N q L * totalGenerator d s N q L) / (N : ℂ) ^ 2 -
      ((∫ p, charge s q L p ^ 2 ∂Measure.pi (lineLaws d) : ℝ) : ℂ)‖ ≤
      dimensionConstant (Fin d) * (1 + (Fintype.card α : ℝ)) ^ 14 * B ^ 32 * N ^ (-(1 : ℝ) / 6) := by
  have h := long_single (lineLaws_invariant d) (symmetricRows_moments hd)
    hl hB hN hu hw hg hq htr (by simpa using hnorm)
  rw [symmetricRows_charge _ _ _ htr, smul_mul_smul_comm, tauA_smul] at h
  rwa [show (N : ℂ)⁻¹ * (N : ℂ)⁻¹ = ((N : ℂ) ^ 2)⁻¹ by ring, ← div_eq_inv_mul] at h

/-- Sharper dependence on separation when all widths are at most one. -/
theorem symmetric_cost (hd : 2 ≤ d) (g : Geometry s B N) (hl : (L ++ M).Nodup)
    (hp : Reorders s (L ++ M) (M ++ L) T) (hq : q.IsHermitian) (htr : trace q = 0) :
    |traceCost (blockUnitary (symmetricGates d s N) L M)
      ((N : ℂ)⁻¹ • totalGenerator d s N q L) ((N : ℂ)⁻¹ • totalGenerator d s N q M) -
      classicalCost (lineLaws d) s q L M T| ≤
      costConstant q * (1 + (Fintype.card α : ℝ)) ^ 14 * B ^ 15 * N ^ (-(1 : ℝ) / 6) := by
  have h := rectangular_cost (symmetricGates d s N) (lineLaws_invariant d) g
    (symmetricRows_moments hd) hl hp hq htr (symmetricGates_block d s g.scale_pos hl)
  rwa [symmetricRows_charge _ _ _ htr, symmetricRows_charge _ _ _ htr] at h

end Kpz.Profile.Scatter
