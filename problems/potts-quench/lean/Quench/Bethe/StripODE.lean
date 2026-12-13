module

public import Quench.Bethe.StripIntegral

/-!
# First-order equations for the Fourier coefficients across the strip
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe

open MeasureTheory Set Real
open scoped ComplexConjugate


namespace Strip

variable {b : ℝ}

def constant (t : ℝ) := ∫ x, residual x * cos (t*x)

theorem W_eq (hb : |b| < π) (t : ℝ) :
    HasDerivAt (W t) (constant t + t * U t b) b := by
  have hc (x : ℝ) : HasDerivAt (fun y => cos (t*y)) (-sin (t*x)*t) x := by
    simpa using ((hasDerivAt_id' x).const_mul t).cos
  have ht := times_cos (tilt_int hb) t
  have hr := times_cos residual_int t
  have hu := times_sin (companion_int hb) t
  have e (x : ℝ) := (companion_deriv hb x).fun_mul (hc x)
  have hf (x : ℝ) :
      (tilt b x - residual x) * cos (t*x) + companion b x * (-sin (t*x)*t) =
        (tilt b x * cos (t*x) - residual x * cos (t*x)) - t*(companion b x*sin (t*x)) := by ring
  simp_rw [hf] at e
  have hh := integral_eq_zero_of_hasDerivAt_of_integrable e
    ((ht.sub hr).sub (hu.const_mul t)) (times_cos (companion_int hb) t)
  have hs : Integrable (fun x => tilt b x * cos (t*x) - residual x * cos (t*x)) := ht.sub hr
  rw [integral_sub hs (hu.const_mul t),integral_sub ht hr,integral_const_mul] at hh
  exact (show (∫ x, tilt b x * cos (t*x)) = constant t + t * U t b by
    unfold constant U; linarith) ▸ W_deriv hb t

theorem U_eq (hb : |b| < π) (t : ℝ) :
    HasDerivAt (U t) (t * W t b) b := by
  have hc (x : ℝ) : HasDerivAt (fun y => sin (t*y)) (cos (t*x)*t) x := by
    simpa using ((hasDerivAt_id' x).const_mul t).sin
  have ht := times_sin (slope_int hb) t
  have hu := times_cos (wave_int hb) t
  have e (x : ℝ) := (wave_deriv hb x).fun_mul (hc x)
  simp_rw [show ∀ x, wave b x * (cos (t*x) * t) = t*(wave b x*cos (t*x)) by intro;ring] at e
  have hh := integral_eq_zero_of_hasDerivAt_of_integrable e
    (ht.add (hu.const_mul t)) (times_sin (wave_int hb) t)
  rw [integral_add ht (hu.const_mul t),integral_const_mul] at hh
  have hk := U_deriv hb t
  simp_rw [neg_mul,integral_neg] at hk
  convert hk using 1
  unfold W
  linarith

def mode (t b : ℝ) := exp (-(t*b)) * (constant t + t * (W t b + U t b))

theorem mode_deriv (hb : |b| < π) (t : ℝ) : HasDerivAt (mode t) 0 b := by
  have hd := (((hasDerivAt_id' b).const_mul t).neg.exp).fun_mul
    ((((W_eq hb t).add (U_eq hb t)).const_mul t).const_add (constant t))
  convert hd using 1
  · rfl
  simp only [Pi.neg_apply,Pi.add_apply]
  ring
end Strip

end Quench.Bethe
end
