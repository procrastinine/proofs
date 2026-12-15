module

public import Kpz.Profile.WavePainleveEvolutionTau

/-!
# Auxiliary derivatives of the logarithmic potentials

The third and fourth derivatives are polynomials in the ratio of
the coefficient B to the affine factor. Every occurrence of that
ratio can therefore be differentiated before the final cancellation.
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.Painleve.Evolution

variable {T : Tilt} {H F : ℝ → ℝ} {A B t : ℝ}
  (hw : Weight T.q 1 H F) (h : Admissible A B) (ht : 0 < t) (x r : ℝ)

include ht

theorem Q_auxiliary (T : Tilt) : HasDerivAt (Q T t x)
    (2*T.q (s t x r)*T.v (s t x r)/(a t)^3) r := by
  have ha := a_pos ht
  have hd := (T.scalar.first _).comp r (s_auxiliary x r t)
  refine ((hd.pow 2).div_const ((a t)^2)).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  ring

theorem Q_second (T : Tilt) : HasDerivAt (deriv (Q T t x))
    (2*(T.v (s t x r)^2 + s t x r*T.q (s t x r)^2 + 2*T.q (s t x r)^4)/(a t)^4) r := by
  have ha := a_pos ht
  have hq := (T.scalar.first _).comp r (s_auxiliary x r t)
  have hv := (T.scalar.second _).comp r (s_auxiliary x r t)
  have hd := (((hq.const_mul 2).mul hv).div_const ((a t)^3))
  refine (hd.congr_of_eventuallyEq (.of_forall fun z =>
    (Q_auxiliary ht x z T).deriv)).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  ring

include hw h

theorem log_third :
    HasDerivAt (phi T F A B t x)
      (-deriv (Q T t x) r + fraction A B (g T t x r)*deriv (rho T t x) r -
        3*fraction A B (g T t x r)^2 * U T t x r * rho T t x r +
        2*fraction A B (g T t x r)^3 * (U T t x r)^3) r := by
  have hc := fraction_deriv (g_auxiliary T ht x r) (h.pos ht x r T)
  have hd := (((Q_auxiliary ht x r T).differentiableAt.hasDerivAt.neg.add
    (hc.mul (rho_auxiliary T ht x r).differentiableAt.hasDerivAt)).sub
    ((hc.pow 2).mul ((U_auxiliary T x r t).pow 2)))
  refine (hd.congr_of_eventuallyEq (.of_forall fun z =>
    phi_value hw ht x z (h.pos ht x z T))).congr_deriv ?_
  simp only [Pi.pow_apply]
  ring

theorem log_fourth :
    HasDerivAt (deriv (phi T F A B t x))
      (-2*(T.v (s t x r)^2 + s t x r*T.q (s t x r)^2 + 2*T.q (s t x r)^4)/(a t)^4 +
        fraction A B (g T t x r)*iteratedDeriv 4 (g T t x) r -
        fraction A B (g T t x r)^2 *
          (4*U T t x r*iteratedDeriv 3 (g T t x) r + 3*rho T t x r^2) +
        12*fraction A B (g T t x r)^3 * (U T t x r)^2 * rho T t x r -
        6*fraction A B (g T t x r)^4 * (U T t x r)^4) r := by
  have hc := fraction_deriv (g_auxiliary T ht x r) (h.pos ht x r T)
  have hU := U_auxiliary T x r t
  have hp := (rho_auxiliary T ht x r).differentiableAt.hasDerivAt
  have h₂ := (second_rho T ht x r).differentiableAt.hasDerivAt
  have hI := (Q_second ht x r T).neg.add (hc.mul h₂)
  have hII := ((((hc.pow 2).const_mul 3).mul hU).mul hp)
  have hIII := ((hc.pow 3).const_mul 2).mul (hU.pow 3)
  refine (((hI.sub hII).add hIII).congr_of_eventuallyEq (.of_forall fun z =>
    (log_third hw h ht x z).deriv)).congr_deriv ?_
  rw [iteratedDeriv_succ,iteratedDeriv_succ,g_second T ht x]
  simp only [Pi.pow_apply,Pi.mul_apply]
  ring

end Kpz.Profile.Painleve.Evolution
