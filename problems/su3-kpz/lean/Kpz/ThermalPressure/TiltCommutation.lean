import Kpz.ThermalPressure.TiltRegularity

/-!
# Interchanging rapidity and coefficient derivatives in the mixture
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


open ThermalHierarchy (Flows)
open Kpz.Profile.Painleve.Evolution (RegularAt d₁ d₂)

lemma real_jet_one {F : Family d} (h : SmoothAxis F) (hr : RealAxis F)
    (i : RowIndex d) (u : ℝ) :
    species F 1 i u = ((deriv (fun y : ℝ => (F i y).re) u : ℝ):ℂ) := by
  have hh := (h i u).differentiableAt.hasDerivAt.comp_ofReal
  have he : HasDerivAt (fun y : ℝ => (F i y).re) (deriv (F i) (u:ℂ)).re u :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hh
  simp only [species,iteratedDeriv_one,he.deriv]
  exact Complex.ext rfl (zero_imag_deriv hh (hr i))

variable {Z : ℝ → Family d} {site : RowIndex d}
    {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}
    (h : Regular Z) (hm : SourceModel site atoms edge)
include h hm

lemma tilt_real (a c : Flows) (t : ℝ) (j : Fin 3) :
    RealAxis (tiltJet Z (siteSource site atoms edge) a c t j) := by
  intro i u
  rw [tiltJet,charge_value (real_jet h _ _) (rational_axis hm _)]
  rfl

theorem tilt_rapid_deriv (a c : Flows) (i : RowIndex d) (t u : ℝ) :
    HasDerivAt (fun s => species (tiltJet Z (siteSource site atoms edge) a c s 0) 1 i u)
      (species (tiltJet Z (siteSource site atoms edge) a c t 1) 1 i u) t := by
  let M := siteSource site atoms edge
  let f := fun s y : ℝ => (tiltJet Z M a c s 0 i y).re
  have hf : RegularAt f t u := tilt_regular h hm a c i t u
  have hp : (fun s => species (tiltJet Z M a c s 0) 1 i u) =
      fun s => (d₂ f s u:ℂ) := funext fun s =>
    real_jet_one (tiltJet_regular h hm a c s 0) (tilt_real h hm a c s 0) i u
  have ha : d₁ f t = fun y : ℝ => (tiltJet Z M a c t 1 i y).re := by
    funext y
    have hh : HasDerivAt (fun s => f s y) (tiltJet Z M a c t 1 i y).re t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (tiltJet_deriv h hm a c t i y)
    exact hh.deriv
  have hu := hf.right.along_left
  have hd : d₂ (d₁ f) t u = deriv (fun y : ℝ => (tiltJet Z M a c t 1 i y).re) u := by
    rw [d₂,ha]
  rw [hf.commute,hd] at hu
  rw [hp,real_jet_one (tiltJet_regular h hm a c t 1) (tilt_real h hm a c t 1)]
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt _ hu


end Kpz.ThermalPressure
