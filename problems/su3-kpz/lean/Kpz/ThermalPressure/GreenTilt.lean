import Kpz.ThermalPressure.GreenVacancy

/-!
# The complex logarithmic mixture and its two thermal derivatives
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open ThermalHierarchy (Flows)

/-- Zeroth, first and second derivatives of an affine flow along a line. -/
def affineJet (a c : Flows) (t : ℝ) : Fin 3 → Flows :=
  ![a+t • c,c,0]

def tiltJet (Z : ℝ → Family d) (M : Family d) (a c : Flows)
    (t : ℝ) (j : Fin 3) : Family d :=
  charge (jets Z t j) (rationalSource M (affineJet a c t j))

variable {Z : ℝ → Family d} {site : RowIndex d}
    {atoms : AtomTable} {edge : ℕ → ℂ → ℂ} {a c : Flows} {t : ℝ}

lemma charge_value {F M : Family d} {B : Field d} (hr : RealAxis F)
    (hx : ∀ i (u : ℝ), M i u = (B i u:ℂ)) (i : RowIndex d) (u : ℝ) :
    charge F M i u = (tilt (ThermalState.Fusion.realPart F) B i u:ℂ) := by
  have hh (j : RowIndex d) : F j u = (ThermalState.Fusion.realPart F j u:ℂ) :=
    Complex.ext rfl ((hr j u).trans (Complex.ofReal_im _).symm)
  rw [charge,Pi.add_apply,Pi.add_apply,Pi.sub_apply,Pi.sub_apply,ver,hor,hx,tilt,
    horizontal,vertical,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_sum,Complex.ofReal_sum]
  simp only [hh]

variable (h : Regular Z) (hm : SourceModel site atoms edge)
include h hm

lemma tiltJet_value (a c : Flows) (t : ℝ) (i : RowIndex d) (u : ℝ) :
    tiltJet Z (siteSource site atoms edge) a c t 0 i u =
      (tilt (logarithm (Z t)) (source (siteSource site atoms edge) (a+t • c)) i u:ℂ) := by
  rw [tiltJet,charge_value (real_jet h _ _) (rational_axis hm _),real_log h]
  rfl

lemma tiltJet_probability (a c : Flows) (t : ℝ) (i : RowIndex d) (u : ℝ) :
    mixedWeight (tiltJet Z (siteSource site atoms edge) a c t 0) i u =
      (probability (Z t) (source (siteSource site atoms edge) (a+t • c)) i u:ℂ) :=
  real_weight (tiltJet_value h hm a c t i u)

lemma tiltJet_regular (a c : Flows) (t : ℝ) (j : Fin 3) :
    SmoothAxis (tiltJet Z (siteSource site atoms edge) a c t j) :=
  (jet_regular h t j).charge (source_regular hm _)

lemma tiltJet_deriv (a c : Flows) (t : ℝ) (i : RowIndex d) (u : ℝ) :
    HasDerivAt (fun s => tiltJet Z (siteSource site atoms edge) a c s 0 i u)
      (tiltJet Z (siteSource site atoms edge) a c t 1 i u) t := by
  let M := siteSource site atoms edge
  have he : HasDerivAt (fun t => source M (a+t • c) i u) (source M c i u) t := by
    simp only [source_line]
    exact line_deriv (source M a) (source M c) i u t
  have ht := ((HasDerivAt.fun_sum (u:=V i) fun j _ => h.log_deriv t j u).sub
    (HasDerivAt.fun_sum (u:=H i) fun j _ => h.log_deriv t j u)).add he
  simp_rw [tiltJet_value h hm]
  rw [tiltJet,charge_value (real_jet h _ _) (rational_axis hm _)]
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ ht


end Kpz.ThermalPressure
