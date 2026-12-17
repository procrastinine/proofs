import Kpz.ThermalPressure.RealTilt

/-!
# The nonlinear correction in each thermal derivative
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

open Kpz.ThermalState.Fusion

namespace Kpz.ThermalPressure

variable {d n : ℕ} {i : RowIndex d} {z : ℂ}


variable {F G X Y : Family d} {Z : ℝ → Family d} {t : ℝ} {B D : ThermalState.Fusion.Field d}

def currentError (G : Family d) : ThermalState.Fusion.Field d := fun i u =>
  edgeValue G i u -
    ((1-base i)*horizontal (ThermalState.Fusion.realPart G) i u +
      base i * vertical (ThermalState.Fusion.realPart G) i u)

lemma Agrees.defect_axis (ha : Agrees F G) (hf : Hol F) (hr : RealAxis G) :
    AtAxis fun i u => defect F i u = (currentError G i u:ℂ) := by
  refine ((ha.edge hf hr).and (ha.neighbours hr)).mono fun i u he => ?_
  rw [defect,he.1,he.2.1,he.2.2,currentError]
  push_cast
  rfl

variable (h : Regular Z) (he : ∀ r, Equation (Z r) (line B D r))

include h he

lemma value_error (i : RowIndex d) (u : ℝ) :
    currentError (jets Z t 0) i u =
      Real.log (mix (base i) (tilt (logarithm (Z t)) (line B D t) i u)) -
        base i * tilt (logarithm (Z t)) (line B D t) i u := by
  have hh : edgeValue (jets Z t 0) i u = valueAt (base i) (horizontal (logarithm (Z t)) i u)
        (vertical (logarithm (Z t)) i u) (line B D t i u) := by
    rw [←log_product h he i u t]
    change (Complex.log _).re + (Complex.log _).re = _
    rw [Complex.log_re,Complex.log_re]
  rw [currentError,real_log h,hh,valueAt,tilt]
  ring

lemma first_error (i : RowIndex d) (u : ℝ) :
    currentError (first Z t) i u =
      (probability (Z t) (line B D t) i u - base i) *
        tilt (ThermalState.Fusion.realPart (first Z t)) D i u := by
  rw [currentError,ThermalState.Fusion.slope h he,slopeAt,tilt]
  ring

lemma second_error (i : RowIndex d) (u : ℝ) :
    currentError (second Z t) i u =
      (probability (Z t) (line B D t) i u - base i) *
        (vertical (ThermalState.Fusion.realPart (second Z t)) i u -
          horizontal (ThermalState.Fusion.realPart (second Z t)) i u) +
      probability (Z t) (line B D t) i u * (1-probability (Z t) (line B D t) i u) *
        tilt (ThermalState.Fusion.realPart (first Z t)) D i u ^ 2 := by
  rw [currentError,curvature h he,driver,curvatureSource]
  ring

end Kpz.ThermalPressure
