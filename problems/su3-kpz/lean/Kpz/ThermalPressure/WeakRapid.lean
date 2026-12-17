import Kpz.ThermalPressure.WeakTangent

/-!
# Rapidity derivatives without choosing a branch on the edge
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open scoped ContDiff
open ThermalHierarchy

variable {F G M X P : Family d} {site : RowIndex d}
variable {D E : (ℝ → ℂ) → ℂ}

/-- Logarithmic differentiation of a nonzero partition ratio is single-valued. -/
def logRapid (Z : Family d) : Family d := fun i z => deriv (Z i) z / Z i z

variable {Z : ℝ → Family d} (h : Regular Z)
include h

lemma logRapid_strip (t : ℝ) (i : RowIndex d) (z : ℂ) (hz : Jet.Strip.inside z) :
    AnalyticAt ℂ (logRapid (Z t) i) z :=
  (h.holomorphic.slice t i hz).deriv.div (h.holomorphic.slice t i hz) (h.nonzero t i z hz)

lemma logRapid_axis (t : ℝ) (i : RowIndex d) (u : ℝ) :
    HasDerivAt (jets Z t 0 i) (logRapid (Z t) i u) (u:ℂ) := by
  have he : Z t i u ∈ Complex.slitPlane := Or.inl (h.positive t i u).1
  exact (h.holomorphic.slice t i (inside_real u)).differentiableAt.hasDerivAt.clog he

lemma logRapid_real (t : ℝ) : RealAxis (logRapid (Z t)) :=
  fun i u => zero_imag_deriv (logRapid_axis h t i u).comp_ofReal (real_jet h t 0 i)

lemma logRapid_shift (t : ℝ) (i : RowIndex d) (u : ℝ) (w : ℂ)
    (hw : Jet.Strip.inside (u+w)) :
    HasDerivAt (fun x : ℝ => (jets Z t 0 i (x+w)).re)
      (logRapid (Z t) i (u+w)).re u := by
  have hd : HasDerivAt (fun z : ℂ => Z t i (z+w)) (deriv (Z t i) (u+w)) (u:ℂ) := by
    simpa using! (h.holomorphic.slice t i hw).differentiableAt.hasDerivAt.comp
      (h₂:=Z t i) (h:=fun z => z+w) _ ((hasDerivAt_id' (u:ℂ)).add_const w)
  have he := log_derivative hd.comp_ofReal (h.nonzero _ _ _ hw)
  change HasDerivAt (fun x : ℝ => (Complex.log (Z t i (x+w))).re) _ _
  simp only [Complex.log_re]
  exact he

lemma logRapid_error (t : ℝ) (i : RowIndex d) (u : ℝ) :
    HasDerivAt (currentError (jets Z t 0) i) (currentError (logRapid (Z t)) i u) u := by
  have ha (j : RowIndex d) :
      HasDerivAt (ThermalState.Fusion.realPart (jets Z t 0) j)
        (ThermalState.Fusion.realPart (logRapid (Z t)) j u) u :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (logRapid_axis h t j u).comp_ofReal
  have hp := logRapid_shift h t i u tip (inside_top u)
  have hm := logRapid_shift h t i u (-tip) (by simpa [sub_eq_add_neg,tip] using inside_bottom u)
  simp only [←sub_eq_add_neg] at hm
  exact (hp.add hm).sub
    (((HasDerivAt.fun_sum (u:=H i) fun j _ => ha j).const_mul (1-base i)).add
      ((HasDerivAt.fun_sum (u:=V i) fun j _ => ha j).const_mul (base i)))

variable {site : RowIndex d} {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}
    (hm : SourceModel site atoms edge)
include hm

lemma tiltJet_rapid (a c : Flows) (t : ℝ) (i : RowIndex d) (u : ℝ) :
    let M := siteSource site atoms edge
    HasDerivAt (tiltJet Z M a c t 0 i)
      (charge (logRapid (Z t)) (species (rationalSource M (a+t • c)) 1) i u) (u:ℂ) := by
  have ha := (source_regular hm (a+t • c) i u).differentiableAt.hasDerivAt
  have hb : species (rationalSource (siteSource site atoms edge) (a+t • c)) 1 i =
      deriv (rationalSource (siteSource site atoms edge) (a+t • c) i) := by
    simp [species]
  dsimp only [charge]
  rw [Pi.add_apply,Pi.add_apply,hb]
  exact ((HasDerivAt.fun_sum (u:=V i) fun j _ => logRapid_axis h t j u).sub
    (HasDerivAt.fun_sum (u:=H i) fun j _ => logRapid_axis h t j u)).add ha

end Kpz.ThermalPressure
