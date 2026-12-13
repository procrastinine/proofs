import Kpz.Profile.WaveExchangeCount
import Kpz.Profile.WaveExchangeTrace
import Kpz.Profile.WaveExchangeUnique

/-!
# Dimension quotients from one-column compressions
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Filter Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator Topology Kronecker ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ}


open Kpz.Rows.Gate

namespace RectangleModule

variable [NeZero d] (R : RectangleModule κ d a s)

lemma integral_trace (ha : a ≤ d) :
    ∀ᶠ t : ℕ in atTop, ∀ D, R.TopEquation (t:ℂ) D →
      tauA D = (rectangleCard ha (t+s):ℂ) / ((rectangleCard ha t:ℂ) * rectangleCard ha s) := by
  filter_upwards [R.top_unique] with t ht D hD
  let U := exteriorRectangle ha t
  rw [ht _ _ hD (U.top_projection R)]
  exact U.trace_projection R ha

lemma integral_card (ha : a ≤ d) {n : ℕ} [NeZero n] (w : Fin n ≃ WIdx d a) :
    ∀ᶠ t : ℕ in atTop, (rectangleCard ha (t+1):ℂ) / (rectangleCard ha t:ℂ) =
      ((t+d).choose a:ℂ) / ((t+a).choose a:ℂ) := by
  filter_upwards [(Exterior.column w ha).integral_trace ha] with t ht
  have he := ht _ (Exterior.equation w ha t)
  rw [tauA, (Exterior.column w ha).card_eq ha,Exterior.diag_trace w ha] at he
  apply mul_left_cancel₀ (inv_ne_zero (show (rectangleCard ha 1:ℂ) ≠ 0 by
    exact_mod_cast (rectangleCard_pos ha 1).ne'))
  rw [he]
  ring

end RectangleModule

variable [NeZero d]

theorem large_card_succ (ha : a ≤ d) :
    ∀ᶠ t : ℕ in atTop, (rectangleCard ha (t+1):ℂ) / (rectangleCard ha t:ℂ) =
      ((t+d).choose a:ℂ) / ((t+a).choose a:ℂ) := by
  let : Nonempty (WIdx d a) := ⟨firstSubset ha⟩
  exact RectangleModule.integral_card ha (Fintype.equivFin _).symm

/-- The quotient at any fixed width follows by taking consecutive
one-column quotients. Only sufficiently large base widths are needed. -/
theorem large_card_ratio (ha : a ≤ d) (s : ℕ) :
    ∀ᶠ t : ℕ in atTop, (rectangleCard ha (t+s):ℂ) / (rectangleCard ha t:ℂ) =
      ∏ r ∈ range s, ((t+r+d).choose a:ℂ) / ((t+r+a).choose a:ℂ) := by
  induction s with
  | zero =>
    filter_upwards with t
    simp [show (rectangleCard ha t:ℂ) ≠ 0 by exact_mod_cast (rectangleCard_pos ha t).ne']
  | succ s ih =>
    filter_upwards [ih,(tendsto_add_atTop_nat s).eventually (large_card_succ ha)] with t ht hs
    rw [prod_range_succ,← ht,← hs, ← add_assoc]
    have hn : (rectangleCard ha (t+s):ℂ) ≠ 0 := by exact_mod_cast (rectangleCard_pos ha _).ne'
    field_simp


end Kpz.Profile.Scatter
