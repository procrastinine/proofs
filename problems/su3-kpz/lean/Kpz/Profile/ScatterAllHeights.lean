import Kpz.Profile.ScatterExteriorRegister

/-!
# Finite trace comparison for arbitrary rectangular heights

Independent rectangular modules are realized as cyclic components of
exterior powers. The two ordered products of their Lax factors are
intertwined by a block unitary, and the corresponding classical charge
is averaged over independent uniform planes of the prescribed ranks.
The estimates allow all heights in the same list.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Rows.Gate Kpz.Lax MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} [NeZero d]
  {a : α → ℕ} (ha : ∀ i, a i ≤ d)
  {s : α → RowLabel} {B N : ℝ} {L M : List α} {q : Matrix (Fin d) (Fin d) ℂ}
  {T : (α → Plane (Fin d)) → α → Plane (Fin d)}

/-- Mixed trace, with the full range of widths and no bound on absolute rapidities. -/
theorem exterior_mixed (hl : (L ++ M).Nodup)
    (hp : Reorders s (L ++ M) (M ++ L) T)
    (hB : 1 ≤ B) (hN : B ≤ N)
    (hu : ∀ i, (s i).r ≤ B) (hw : ∀ i, 1 ≤ B * (s i).r)
    (hg : ∀ i j, i ≠ j → 1 ≤ B * |(s j).v - (s i).v|)
    (hq : q.IsHermitian) (htr : trace q = 0) (hnorm : (trace (q * q)).re = d) :
    let U := blockUnitary (exteriorGates ha s N) L M
    ‖tauA (Uᴴ * exteriorCharge ha s N q L * U * exteriorCharge ha s N q M) / (N : ℂ) ^ 2 -
      classicalMixed (planeLaws d a) s q L M T‖ ≤
      dimensionConstant (Fin d) * (1 + (Fintype.card α : ℝ)) ^ 14 * B ^ 32 * N ^ (-(1 : ℝ) / 6) := by
  have h := long_mixed (exteriorGates ha s N) (planeLaws_invariant d a)
    (exteriorRows_moments ha s N) hl hp hB hN hu hw hg hq htr (by simpa using hnorm)
    (exteriorGates_block ha s (zero_lt_one.trans_le (hB.trans hN)) hl)
  rw [exteriorRows_charge _ _ _ htr, exteriorRows_charge _ _ _ htr, quantumMixed_div] at h
  exact h

/-- Single trace for the same family of actual generators. -/
theorem exterior_single (hl : L.Nodup) (hB : 1 ≤ B) (hN : B ≤ N)
    (hu : ∀ i, (s i).r ≤ B) (hw : ∀ i, 1 ≤ B * (s i).r)
    (hg : ∀ i j, i ≠ j → 1 ≤ B * |(s j).v - (s i).v|)
    (hq : q.IsHermitian) (htr : trace q = 0) (hnorm : (trace (q * q)).re = d) :
    ‖tauA (exteriorCharge ha s N q L * exteriorCharge ha s N q L) / (N : ℂ) ^ 2 -
      ((∫ p, charge s q L p ^ 2 ∂Measure.pi (planeLaws d a) : ℝ) : ℂ)‖ ≤
      dimensionConstant (Fin d) * (1 + (Fintype.card α : ℝ)) ^ 14 * B ^ 32 * N ^ (-(1 : ℝ) / 6) := by
  have h := long_single (planeLaws_invariant d a) (exteriorRows_moments ha s N)
    hl hB hN hu hw hg hq htr (by simpa using hnorm)
  rw [exteriorRows_charge _ _ _ htr, smul_mul_smul_comm, tauA_smul] at h
  rwa [show (N : ℂ)⁻¹ * (N : ℂ)⁻¹ = ((N : ℂ) ^ 2)⁻¹ by ring, ← div_eq_inv_mul] at h

/-- Sharper dependence on separation when all widths are at most one. -/
theorem exterior_cost (g : Geometry s B N) (hl : (L ++ M).Nodup)
    (hp : Reorders s (L ++ M) (M ++ L) T) (hq : q.IsHermitian) (htr : trace q = 0) :
    |traceCost (blockUnitary (exteriorGates ha s N) L M)
      ((N : ℂ)⁻¹ • exteriorCharge ha s N q L) ((N : ℂ)⁻¹ • exteriorCharge ha s N q M) -
      classicalCost (planeLaws d a) s q L M T| ≤
      costConstant q * (1 + (Fintype.card α : ℝ)) ^ 14 * B ^ 15 * N ^ (-(1 : ℝ) / 6) := by
  have h := rectangular_cost (exteriorGates ha s N) (planeLaws_invariant d a) g
    (exteriorRows_moments ha s N) hl hp hq htr (exteriorGates_block ha s g.scale_pos hl)
  rwa [exteriorRows_charge _ _ _ htr, exteriorRows_charge _ _ _ htr] at h

end Kpz.Profile.Scatter
