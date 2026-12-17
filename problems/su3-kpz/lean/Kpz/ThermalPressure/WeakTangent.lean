import Kpz.ThermalPressure.WeakCharge
import Kpz.ThermalPressure.GreenDrift

/-!
# The shifted Green identity for arbitrary affine flow variations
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

open scoped ComplexConjugate

lemma edge_reflection {f : ℂ → ℂ} (ha : ∀ z, Jet.Strip.inside z → AnalyticAt ℂ f z)
    (hr : ∀ u : ℝ, (f u).im = 0) (u : ℝ) : f (u+tip) = conj (f (u-tip)) := by
  let g := fun z : ℂ => f (u+z)
  have hg (z : ℂ) (hz : Jet.Strip.inside z) : AnalyticAt ℂ g z :=
    (ha (u+z) (by simpa [Jet.Strip.inside] using hz)).comp
      (f:=fun z : ℂ => u+z) (analyticAt_const.add analyticAt_id)
  have he : g tip = conj (g (conj tip)) := by
    refine half_identity (f:=g) (g:=fun z => conj (g (conj z)))
      (fun z hz => hg z (half_inside hz))
      (fun z hz => broadcast (hg (conj z) (by
        simpa [Jet.Strip.inside] using half_inside hz))) ?_
    intro x
    dsimp only [g]
    rw [Complex.conj_ofReal,←Complex.ofReal_add]
    exact Complex.ext (by simp) (by simp only [Complex.conj_im,hr,neg_zero])
  rw [show conj tip = -tip by rw [tip,map_div₀,map_ofNat,Complex.conj_I,neg_div]] at he
  simpa only [g,sub_eq_add_neg] using he

lemma defect_axis (h : ∀ i z, Jet.Strip.inside z → AnalyticAt ℂ (F i) z) (hr : RealAxis F)
    (i : RowIndex d) (u : ℝ) : defect F i u = (currentError F i u:ℂ) := by
  have he : rim F i u = (edgeValue F i u : ℂ) := by
    change F i (u+tip) + F i (u-tip) = (((F i (u+tip)).re + (F i (u-tip)).re:ℝ):ℂ)
    rw [edge_reflection (h i) (hr i) u]
    apply Complex.ext <;> simp
  have hh (j : RowIndex d) : F j u = (ThermalState.Fusion.realPart F j u:ℂ) :=
    Complex.ext rfl ((hr j u).trans (Complex.ofReal_im _).symm)
  rw [defect,he,currentError,hor,ver,horizontal,vertical]
  push_cast
  simp only [hh]

variable {Z : ℝ → Family d} {a c : Flows} {t : ℝ} {atoms : AtomTable}
    {edge : ℕ → ℂ → ℂ} (h : Regular Z) (hm : SourceModel site atoms edge)
    (he : ∀ s, Equation (Z s) (line (source (siteSource site atoms edge) a)
      (source (siteSource site atoms edge) c) s))

include h hm he

theorem weak_tangent (t : ℝ) :
    let M := siteSource site atoms edge
    let F := tiltJet Z M a c t 1
    let P := mixedWeight (tiltJet Z M a c t 0)
    WeakGreen site F (P*F) (((2*π:ℝ):ℂ) • contact c 0) := by
  have ha (i : RowIndex d) (z : ℂ) (hz : Jet.Strip.inside z) :
      AnalyticAt ℂ (first Z t i) z := h.first.slice t i hz
  have hr : RealAxis (first Z t) := real_jet h t 1
  apply (weak_rational hm c).tangent ha (tiltJet_smooth h hm a c t)
  intro i u
  rw [defect_axis ha hr,first_error h he,Pi.mul_apply,Pi.mul_apply,Pi.sub_apply,Pi.sub_apply,priorWeight,
    tiltJet_probability h hm,source_line,charge_value hr (rational_axis hm _)]
  push_cast
  rfl

end Kpz.ThermalPressure
