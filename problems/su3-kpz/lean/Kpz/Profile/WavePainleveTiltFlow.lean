module

public import Kpz.Profile.WavePainleveTilt

/-!
# Two spatial derivatives of the primitive and the sign of the curvature
-/

@[expose] public section

noncomputable section

open Set Filter Real MeasureTheory
open scoped Topology Interval

namespace Kpz.Profile.Painleve.Tilt

variable (T : Tilt) {y s u : ℝ}

def P (y s : ℝ) := T.X y s * T.Y y s

def p (y s : ℝ) := T.q s * (T.X y s ^ 2 + T.Y y s ^ 2)

def R (y s : ℝ) := T.q s * (T.X y s ^ 2 - T.Y y s ^ 2)

def G (y s : ℝ) := (s-y^2+2*T.q s^2)*T.P y s -
    T.v s*(T.X y s^2 + T.Y y s^2) + y*T.R y s

def J (y s : ℝ) := T.R y s - 2*y*T.P y s

def K (y s : ℝ) := (s+y^2+2*T.q s^2)*T.p y s - 4*T.q s*T.v s*T.P y s -
    2*T.P y s - 2*y*T.v s*(T.X y s^2 - T.Y y s^2)

def E (y s : ℝ) := (s+3*y^2-2*T.q s^2)*T.P y s - 3*T.G y s - 2*y*T.R y s

lemma cumulative (hy : 0 ≤ y) : Cumulative (T.X y) (T.Y y) y (T.G y) := by
  have h := T.primitive hy
  simpa only [show T.G y = (fun s => (s-y^2+2*T.q s^2)*T.X y s*T.Y y s -
      T.v s*(T.X y s^2 + T.Y y s^2) + y*T.q s*(T.X y s^2 - T.Y y s^2)) by
    funext s
    simp only [G, P, R, mul_assoc] ] using h

lemma dP (hy : 0 < y) (s : ℝ) : HasDerivAt (fun z => T.P z s)
    (T.v s*(T.X y s^2 - T.Y y s^2) - y*T.p y s) y := by
  convert (T.first hy s).mul (T.second hy s) using 1
  · rfl
  unfold p
  ring

lemma dR (hy : 0 < y) (s : ℝ) : HasDerivAt (fun z => T.R z s)
    ((s-y^2+2*T.q s^2)*T.p y s - 4*T.q s*T.v s*T.P y s) y := by
  convert (((T.first hy s).pow 2).sub ((T.second hy s).pow 2)).const_mul (T.q s) using 1
  · rfl
  simp [P,p]
  ring

lemma dG (hy : 0 < y) (s : ℝ) : HasDerivAt (fun z => T.G z s) (T.J y s) y := by
  have ha := (((hasDerivAt_id' y).pow 2).const_sub s).add_const (2*T.q s^2)
  have hb := (((T.first hy s).pow 2).add ((T.second hy s).pow 2)).const_mul (T.v s)
  convert (((ha.mul (T.dP hy s)).sub hb).add ((hasDerivAt_id' y).mul (T.dR hy s))) using 1
  · rfl
  simp [J,R,P,p]
  ring

lemma dJ (hy : 0 < y) (s : ℝ) : HasDerivAt (fun z => T.J z s) (T.K y s) y := by
  convert (T.dR hy s).sub (((hasDerivAt_id' y).const_mul 2).mul (T.dP hy s)) using 1
  · rfl
  simp [K,P,p]
  ring

lemma edgeR (hy : 0 ≤ y) (s : ℝ) : HasDerivAt (T.R y)
    (T.v s*(T.X y s^2 - T.Y y s^2) + y*T.p y s) s := by
  have h := T.pair hy
  convert (T.scalar.first s).mul (((h.first s).pow 2).sub ((h.second s).pow 2)) using 1
  · rfl
  simp [p]
  ring

/-- Only the first term on the right contributes to the limiting curvature. -/
lemma edgeE (hy : 0 ≤ y) (s : ℝ) :
    HasDerivAt (T.E y) (T.K y s - 4*T.q s^2*T.p y s) s := by
  have ha := ((hasDerivAt_id' s).add_const (3*y^2)).sub
    (((T.scalar.first s).pow 2).const_mul 2)
  have hb := (T.cumulative hy).first s
  convert ((ha.mul ((T.pair hy).product s)).sub (hb.const_mul 3)).sub
    ((T.edgeR hy s).const_mul (2*y)) using 1
  · rfl
  simp [K,P,p]
  ring

end Kpz.Profile.Painleve.Tilt
