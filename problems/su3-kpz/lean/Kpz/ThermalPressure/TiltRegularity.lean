import Kpz.ThermalPressure.GreenTilt
import Kpz.Profile.WavePainleveEvolutionMixed

/-!
# Joint regularity in temperature and rapidity on the real axis
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open ThermalHierarchy (Flows)
open Kpz.Profile.Painleve.Evolution (RegularAt d₁ d₂)
open scoped ContDiff

variable {Z : ℝ → Family d} {site : RowIndex d}
    {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}
    (h : Regular Z) (hm : SourceModel site atoms edge)

include h in
lemma pressure_axis (i : RowIndex d) (t u : ℝ) :
    AnalyticAt ℝ (fun p : ℝ × ℝ => logarithm (Z p.1) i p.2) (t,u) := by
  obtain ⟨g,hg,he⟩ := h.holomorphic t i u (inside_real u)
  have hs : AnalyticAt ℝ (fun p : ℝ × ℝ => ((p.1:ℂ), (p.2:ℂ))) (t,u) :=
    ((Complex.ofRealCLM.analyticAt _).fun_comp analyticAt_fst).prod
      ((Complex.ofRealCLM.analyticAt _).fun_comp analyticAt_snd)
  have ht : Tendsto (fun p : ℝ × ℝ => (p.1,(p.2:ℂ))) (𝓝 (t,u)) (𝓝 (t,(u:ℂ))) :=
    continuous_fst.continuousAt.prodMk_nhds
      ((Complex.continuous_ofReal.comp continuous_snd).continuousAt)
  have hz : AnalyticAt ℝ (fun p : ℝ × ℝ => Z p.1 i p.2) (t,u) :=
    ((hg.restrictScalars (𝕜:=ℝ)).comp_of_eq hs rfl).congr (ht.eventually he)
  have hv := (Complex.reCLM.analyticAt _).fun_comp hz
  exact (analyticAt_log (h.positive t i u).1).comp_of_eq hv rfl

include hm in
lemma source_axis_analytic (c : Flows) (i : RowIndex d) (u : ℝ) :
    AnalyticAt ℝ (source (siteSource site atoms edge) c i) u := by
  let f := rationalSource (siteSource site atoms edge) c i
  have hf : AnalyticAt ℂ f u := source_regular hm c i u
  have hx := (hf.restrictScalars (𝕜:=ℝ)).fun_comp (Complex.ofRealCLM.analyticAt u)
  exact ((Complex.reCLM.analyticAt _).fun_comp hx).congr
    (Eventually.of_forall fun x => by
      change (rationalSource _ c i x).re = _
      rw [rational_axis hm,Complex.ofReal_re])

include h hm

lemma tilt_regular (a c : Flows) (i : RowIndex d) (t u : ℝ) :
    RegularAt (fun r y => (tiltJet Z (siteSource site atoms edge) a c r 0 i y).re) t u := by
  apply AnalyticAt.contDiffAt
  simp only [tiltJet_value h hm,Complex.ofReal_re,source_line,tilt,line,
    vertical,horizontal]
  exact ((Finset.analyticAt_fun_sum _ fun j _ => pressure_axis h j t u).fun_sub
    (Finset.analyticAt_fun_sum _ fun j _ => pressure_axis h j t u)).fun_add
      (((source_axis_analytic hm a i u).fun_comp analyticAt_snd).fun_add
        (analyticAt_fst.fun_mul ((source_axis_analytic hm c i u).fun_comp analyticAt_snd)))


end Kpz.ThermalPressure
