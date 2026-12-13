module

public import Kpz.Profile.WavePainleveWeight
public import Kpz.Profile.WavePainleveTiltFlow

/-!
# An integration by parts formula for spatial curvature at any weight
-/

@[expose] public section

noncomputable section

open Set Filter Real MeasureTheory
open scoped Topology Interval

namespace Kpz.Profile.Painleve.Tilt

variable (T : Tilt) {y s u : ℝ}
  {β : ℝ} {H F S : ℝ → ℝ}

/-- A primitive for the terms that do not contribute to the limiting
curvature. Its growth at the right endpoint cancels the derivative of
the centring polynomial. -/
def curvatureFlux (H F S : ℝ → ℝ) (y s : ℝ) : ℝ :=
  (-2*s + 6*y^2 - (12 - 4*F s) * T.q s^2 - 2*S s) * T.P y s +
  ((6 - 3*F s) * T.v s - T.q s * (H s * F s)) * (T.X y s^2 + T.Y y s^2) -
  (6 - F s) * y * T.R y s

lemma norm_pair_deriv (hy : 0 ≤ y) (s : ℝ) :
    HasDerivAt (fun x => T.X y x^2 + T.Y y x^2)
      (y * (T.X y s^2 - T.Y y s^2) + 4 * T.q s * T.P y s) s := by
  have h := T.pair hy
  refine (((h.first s).pow 2).add ((h.second s).pow 2)).congr_deriv ?_
  simp only [P]
  ring

set_option maxHeartbeats 800000 in
/-- Integration in s now reduces the second spatial derivative to a
weighted average against the probability density p. -/
theorem curvatureFlux_deriv (hw : Weight T.q β H F)
    (hS : ∀ x, HasDerivAt S (F x - 1) x) (hy : 0 ≤ y) (s : ℝ) :
    HasDerivAt (T.curvatureFlux H F S y)
      (F s * T.K y s - curvatureWeight β T.q T.v H F S s * T.p y s) s := by
  have hf := hw.second s
  have hq := T.scalar.first s
  have ha := ((((hasDerivAt_id' s).const_mul (-2)).add_const (6*y^2)).sub
    (((hf.const_mul 4).const_sub 12).mul (hq.pow 2))).sub ((hS s).const_mul 2)
  have hb := (((hf.const_mul 3).const_sub 6).mul (T.scalar.second s)).sub
    (hq.mul ((hw.first s).mul hf))
  have hc := (hf.const_sub 6).mul_const y
  have hh := ((ha.mul ((T.pair hy).product s)).add (hb.mul
    (T.norm_pair_deriv hy s))).sub (hc.mul (T.edgeR hy s))
  refine hh.congr_deriv ?_
  simp only [curvatureWeight,K,P,p,R,Pi.pow_apply,Pi.mul_apply,Pi.sub_apply]
  field_simp [(T.scalar.positive s).ne']
  ring

end Kpz.Profile.Painleve.Tilt
