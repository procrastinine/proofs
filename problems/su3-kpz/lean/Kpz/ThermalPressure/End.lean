import Kpz.ThermalPressure.Forcing
import Kpz.ThermalPressure.Rational

/-!
# The pressure expansion with its width difference for finite thermal lines
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open ThermalHierarchy

def WidthExpansion (F : Family d) (J : ℂ) : Prop :=
  ∃ Y, Agrees Y F ∧ Outer Y J ∧ Growth 1 5 (forward (Y - J • leading))

variable {Z : ℝ → Family d} {M : Family d} {a b : Flows}

theorem end_difference (h : Regular Z)
    (he : ∀ r, Equation (Z r) (source M (a+r • b)))
    {site : RowIndex d} {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}
    (hm : SourceModel site atoms edge) (hM : M = siteSource site atoms edge)
    {e : Fin 3 → ℂ} {t : ℝ} (hk : ∀ j, ConeBound (profile Z t j) (e j)) (j : Fin 3) :
    WidthExpansion (jets Z t j) (e j) := by
  subst M
  simp only [source_line] at he
  obtain ⟨U,hu,heq⟩ := extend_outer hk
  have ha (j : Fin 3) : Agrees (U j) (jets Z t j) :=
    heq.mono fun _ _ hx hz => hx hz j
  have hf (j : Fin 3) := (hu j).far
  have hx := (hf 0).charge (rational_far hm (a+t • b))
  have hy := (hf 1).charge (rational_far hm b)
  have hs := (ha 0).charge_axis (real_jet h _ _) (rational_axis hm (a+t • b))
  rw [real_log h,source_line] at hs
  have hr := (ha 1).charge_axis (real_jet h _ _) (rational_axis hm b)
  exact ⟨_,ha j,hu j,
    gradient_leading (hu j).hol (hu j).error (forcing h he ha hf hx hy hs hr j)⟩

end Kpz.ThermalPressure
