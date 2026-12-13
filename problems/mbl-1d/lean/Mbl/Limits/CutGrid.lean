module

public import Mbl.Limits.CutBudget

/-!
# A single random search budget for all lengths

Take the first integer budget for which every length has a successful
test. The exceptional set where no budget works has probability zero.
The resulting budget is measurable and has an exponential tail.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open MeasureTheory Filter
open scoped Topology ENNReal

namespace CutScale

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ u : ℝ} {l₀ : ℕ} {s : ℕ → ℕ → Set Ω}

/-- The failure bound is needed only after tests at the same length
have failed. No relation between different lengths is assumed. -/
theorem grid (hμ : 0 < μ) (hl : 0 < l₀) (hs : ∀ l j, MeasurableSet (s l j))
    (hfail : ∀ l, l₀ ≤ l → ∀ j, P.real (miss s l (j+1)) ≤
      (1 - Real.exp (-μ*l)) * P.real (miss s l j)) :
    ∃ Y : Ω → ℝ, Measurable Y ∧ (∀ ω, 0 ≤ Y ω) ∧
      (∃ K : ℝ, 0 < K ∧ ∀ u : ℝ, 1 ≤ u → P.real {ω | u < Y ω} ≤ K * Real.exp (-u)) ∧
      ∀ᵐ ω ∂P, ∀ l : ℕ, l₀ ≤ l →
        ∃ j : ℕ, ω ∈ s l j ∧ (j+1 : ℝ) * l ≤ Y ω * (l : ℝ)^2 * Real.exp (μ*l) := by
  let L := (1 - Real.exp (-1))⁻¹
  have hL : 0 < L := inv_pos.mpr (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by norm_num)))
  obtain ⟨Y,hY,ht,ha⟩ := budget (P := P) (B := fun n => bad s μ l₀ n)
    (fun n => measurable_bad hs μ l₀ n) hL
    (fun n hn => bad_bound hμ (show 1 ≤ (n : ℝ) by exact_mod_cast hn) hfail)
  refine ⟨fun ω => (Y ω : ℝ), (measurable_from_nat (f := fun n => (n : ℝ))).comp hY,
    fun _ => Nat.cast_nonneg _, ht, ?_⟩
  filter_upwards [ha] with ω hω
  exact search_success hl (Nat.cast_nonneg _) hω.2

end CutScale

end Mbl.Limits
