import Kpz.ThermalPressure.StripProfile
import Kpz.ThermalPressure.WeightContact
import Kpz.ThermalPressure.End

/-!
# Control of the regular part of a thermal source on both strip edges
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open Metric

variable {F G : Family d} {p q : ℕ} {J : ℂ} {Z : ℝ → Family d} {t : ℝ}

lemma Growth.decays_of_agrees (h : Growth p q F) (hp : p < q) (he : Agrees F G) :
    Decays G := by
  intro ε hε
  obtain ⟨R,hR,hr⟩ := Remote.and (h.small hp hε) he
  refine ⟨2*R,fun i z hz hu => ?_⟩
  have hx : R*(1+|z.im|) ≤ scale i z := by
    change 2*R ≤ scale i z at hu
    exact (mul_le_mul_of_nonneg_left (show 1+|z.im| ≤ 2 by
      have := (show |z.im| ≤ 1/2 from hz)
      linarith) (by linarith : 0 ≤ R)).trans (by linarith)
  rw [←(hr i z hx).2 hz]
  exact (hr i z hx).1

lemma WidthExpansion.full_strip (h : WidthExpansion F J)
    (ha : ∀ i z, Jet.Strip.inside z → AnalyticAt ℂ (F i) z) : OnStrip F := by
  obtain ⟨Y,he,hh,_⟩ := h
  exact (hh.far.size.decays_of_agrees (by decide) he).onStrip ha

/-- Even at an edge of the strip we may differentiate the far-field matching
along the real line. Exponentiating the logarithm first avoids a branch choice. -/
lemma Agrees.logRapid (h : Agrees F (jets Z t 0)) (hf : Hol F) (hz : Regular Z) :
    Agrees (species F 1) (logRapid (Z t)) := by
  refine ((Remote.disk h).and hf).mono fun i z he ht => ?_
  obtain ⟨r,_,hr,hb⟩ := he.1
  let s := fun x : ℝ => z+x
  have hs : HasDerivAt s 1 0 := by
    simpa only [s] using
      (show HasDerivAt Complex.ofReal 1 0 from Complex.ofRealCLM.hasDerivAt).const_add z
  have h₀ : s 0 = z := by simp [s]
  have he' : (fun x => Complex.exp (F i (s x))) =ᶠ[𝓝 0] fun x => Z t i (s x) := by
    have h₁ : s 0 ∈ ball (z.re : ℂ) r := by rw [h₀];exact hr
    filter_upwards [hs.continuousAt.eventually (isOpen_ball.mem_nhds h₁)] with x hx
    have h₁ : Jet.Strip.inside (s x) := by simpa [s,Jet.Strip.inside] using ht
    rw [hb _ hx h₁]
    exact Complex.exp_log (hz.nonzero t i _ h₁)
  have hh := he.2.differentiableAt.hasDerivAt.cexp
  have hh' := (hz.holomorphic.slice t i ht).differentiableAt.hasDerivAt
  rw [← h₀] at hh hh'
  have hd := ((hh.comp 0 hs).congr_of_eventuallyEq he'.symm).unique (hh'.comp 0 hs)
  simp only [h₀,mul_one] at hd
  simp only [species,iteratedDeriv_one,ThermalPressure.logRapid]
  rw [←hd, show Complex.exp (F i z) = Z t i z by simpa only [h₀] using he'.eq_of_nhds]
  exact (mul_div_cancel_left₀ _ (hz.nonzero t i z ht)).symm

lemma rapid_full_strip (h : WidthExpansion (jets Z t 0) J) (hz : Regular Z) :
    OnStrip (logRapid (Z t)) := by
  obtain ⟨Y,he,hh,_⟩ := h
  exact ((hh.far.size.jet hh.hol 1).decays_of_agrees (by decide)
    (he.logRapid hh.hol hz)).onStrip (logRapid_strip hz t)

end Kpz.ThermalPressure
