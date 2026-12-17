import Kpz.ThermalPressure.GreenDrift

/-!
# Balance for the logarithmic mixture in both directions
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open ThermalHierarchy (Flows)

variable {Z : ℝ → Family d} {site : RowIndex d}
    {atoms : AtomTable} {edge : ℕ → ℂ → ℂ} {a c : Flows} {t : ℝ} {J K : ℂ}

theorem tiltJet_balance (h : Regular Z) (hm : SourceModel site atoms edge)
    (he : ∀ r, Equation (Z r) (source (siteSource site atoms edge) (a+r • c)))
    (hv : WidthExpansion (jets Z t 0) J) (hd : WidthExpansion (jets Z t 1) K) :
    let Y := tiltJet Z (siteSource site atoms edge) a c t
    GreenBalance (mixedWeight (Y 0)) (species (Y 0) 1) ∧
    GreenBalance (mixedWeight (Y 0)) (Y 1) := by
  let M := siteSource site atoms edge
  let B := source M a
  let D := source M c
  let Y := tiltJet Z M a c t
  obtain ⟨U,ha,hU,_⟩ := hv
  obtain ⟨W,hb,hW,_⟩ := hd
  let X := charge U (rationalSource M (a+t • c))
  let X' := charge W (rationalSource M c)
  have hX : Far X := hU.far.charge (rational_far hm _)
  have hX' : Far X' := hW.far.charge (rational_far hm _)
  have hs := ha.charge_axis (real_jet h _ _) (rational_axis hm (a+t • c))
  rw [real_log h,source_line] at hs
  have hr := hb.charge_axis (real_jet h _ _) (rational_axis hm c)
  have hE : ∀ r, Equation (Z r) (line B D r) := by simpa only [source_line] using he
  have hv := green_value h hE hs (rational_relation hm _) ha hU.hol hX rfl
  have hd := green_tangent h hE hs (rational_relation hm c) hb hW.hol hX hX' hr rfl
  have hx : Agrees X (Y 0) := ha.charge _
  have hy : Agrees X' (Y 1) := hb.charge _
  have hp : AtAxis fun i u => mixedWeight X i u = mixedWeight (Y 0) i u := by
    refine Remote.mono hx fun i z hg u hu => ?_
    subst z
    simp only [mixedWeight,rate,increment,expm,Pi.add_apply,Pi.mul_apply,Pi.inv_apply,
      hg (inside_real u)]
  exact ⟨(hv.rapid hX).balance (hX.hol.jet_analytic 1) (hx.derivatives 1) hp,
    hd.balance hX'.hol (Remote.mono hy fun i z hh u hu => by subst z;exact hh (inside_real u)) hp⟩


end Kpz.ThermalPressure
