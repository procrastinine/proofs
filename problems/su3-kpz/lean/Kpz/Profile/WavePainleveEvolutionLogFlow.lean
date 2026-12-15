module

public import Kpz.Profile.WavePainleveEvolutionTau

/-!
# Derivatives of the logarithmic potentials

The time derivative of the slope and the second spatial derivative
separate into the contribution of the stationary weight and the
variation of the affine factor.
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.Painleve.Evolution

variable {T : Tilt} {H F : ℝ → ℝ} {A B t : ℝ}
  (hw : Weight T.q 1 H F) (h : Admissible A B) (ht : 0 < t) (x r : ℝ)

include hw h ht

theorem log_mixed :
    HasDerivAt (fun u => deriv (logTau T F A B u x) r)
      (((s t x r + 3*(y t x)^2)*T.q (s t x r)^2 - H (s t x r))/(3*(a t)^4)
        + fraction A B (g T t x r)*deriv (fun u => deriv (g T u x) r) t
        - (fraction A B (g T t x r))^2 *
          deriv (fun u => g T u x r) t * U T t x r) t := by
  have ha := a_pos ht
  have hL : HasDerivAt (fun u => H (s u x r)/a u)
      (((s t x r + 3*(y t x)^2)*T.q (s t x r)^2 - H (s t x r))/(3*(a t)^4)) t := by
    have hd := (hw.first (s t x r)).comp t (s_time x r ht)
    refine (hd.div (a_time ht) ha.ne').congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
  have hc := (fraction_deriv (g_time T ht x r).differentiableAt.hasDerivAt
    (h.pos ht x r T)).mul (linearized T ht x r).differentiableAt.hasDerivAt
  refine ((hL.add hc).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with u hu
    rw [(log_first hw hu x r (h.pos hu x r T)).deriv]
    simp only [Pi.add_apply,Pi.mul_apply,g_first T hu]
  rw [g_first T ht]
  ring

theorem log_transverse :
    HasDerivAt (deriv (fun v => logTau T F A B t v r))
      ((H (s t x r)/2-(y t x)^2*T.q (s t x r)^2)/(a t)^4
        + fraction A B (g T t x r)*iteratedDeriv 2 (fun v => g T t v r) x
        - (fraction A B (g T t x r))^2 * (deriv (fun v => g T t v r) x)^2) x := by
  have ha := a_pos ht
  have hL : HasDerivAt (fun v => H (s t v r)*(y t v/(a t)^2))
      ((H (s t x r)/2-(y t x)^2*T.q (s t x r)^2)/(a t)^4) x := by
    have hd := (hw.first (s t x r)).comp x (s_position x r ht)
    refine (hd.mul ((y_position x t).div_const ((a t)^2))).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
    ring
  have hc := (fraction_deriv (g_position T ht x r).differentiableAt.hasDerivAt
    (h.pos ht x r T)).mul (second_position T ht x r).differentiableAt.hasDerivAt
  refine ((hL.add hc).congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact .of_forall fun v => (log_spatial hw ht v r h).deriv
  rw [iteratedDeriv_succ,iteratedDeriv_one]
  ring

end Kpz.Profile.Painleve.Evolution
