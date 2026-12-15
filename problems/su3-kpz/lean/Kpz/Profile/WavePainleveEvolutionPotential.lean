module

public import Kpz.Profile.WavePainleveEvolutionAiry

/-!
# The primitive and the linearized KP-II equation

The position derivative of the primitive is proportional to the signed
difference of squares. A second derivative, together with the evolution
of the distribution function, gives the linearized potential equation.
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.Painleve.Evolution

variable (T : Tilt) {t : ℝ} (ht : 0 < t) (x r : ℝ)

include ht

theorem g_time : HasDerivAt (fun u => g T u x r)
    ((2*T.q (s t x r)^2 * U T t x r - T.v (s t x r)*C T (y t x) (s t x r) -
      y t x*R T (y t x) (s t x r))/(3*(a t)^2)) t := by
  have h := along_G T (y_time x ht) (s_time x r ht)
  refine ((a_time ht).mul h).congr_deriv ?_
  rw [primitive_eq,U]
  have ha := a_pos ht
  field_simp
  ring

theorem g_position : HasDerivAt (fun v => g T t v r)
    (R T (y t x) (s t x r)/(2*a t)) x := by
  have h := along_G T (y_position x t) (s_position x r ht)
  refine (h.const_mul (a t)).congr_deriv ?_
  have ha := a_pos ht
  field_simp
  ring

theorem second_position : HasDerivAt (deriv (fun v => g T t v r))
    (((s t x r+2*T.q (s t x r)^2+(y t x)^2)*T.p |y t x| (s t x r) +
      2*y t x*T.v (s t x r)*D T (y t x) (s t x r) -
      4*T.q (s t x r)*T.v (s t x r)*U T t x r)/(4*(a t)^3)) x := by
  rw [show deriv (fun v => g T t v r) = (fun v => R T (y t v) (s t v r)/(2*a t))
    from funext (fun v => (g_position T ht v r).deriv)]
  have h := along_R T (y_position x t) (s_position x r ht)
  refine (h.div_const (2*a t)).congr_deriv ?_
  have ha := a_pos ht
  unfold U
  field_simp
  ring

theorem g_first : deriv (g T t x) = U T t x :=
  funext fun z => (g_auxiliary T ht x z).deriv

theorem g_second : iteratedDeriv 2 (g T t x) = rho T t x := by
  rw [iteratedDeriv_succ',g_first T ht x,iteratedDeriv_one]
  exact funext fun z => (U_auxiliary T x z t).deriv

theorem g_third : iteratedDeriv 3 (g T t x) r =
    p₁ T (y t x) (s t x r)/(a t)^2 := by
  rw [iteratedDeriv_succ,g_second T ht x]
  exact (rho_auxiliary T ht x r).deriv

theorem g_fourth : iteratedDeriv 4 (g T t x) r =
    p₂ T (y t x) (s t x r)/(a t)^3 := by
  rw [iteratedDeriv_succ',g_first T ht x,third_U T ht x r]

/-- The primitive evolves by the same third derivative as the
distribution function, with the flux appearing before differentiation. -/
theorem pair_evolution :
    deriv (fun u => g T u x r) t + iteratedDeriv 3 (g T t x) r / 3 =
      2 * Q T t x r * deriv (g T t x) r := by
  rw [(g_time T ht x r).deriv,g_third T ht x r,g_first T ht x,p₁,U,Q]
  ring

theorem pair_square :
    (rho T t x r)^2 / 4 - (deriv (fun v => g T t v r) x)^2 =
      Q T t x r * (U T t x r)^2 := by
  rw [(g_position T ht x r).deriv,rho,Q,R,U]
  change (T.q (s t x r) * C T (y t x) (s t x r) / a t)^2 / 4 - _ = _
  have ha := a_pos ht
  field_simp
  linear_combination (4*T.q (s t x r)^2) * product_difference T (y t x) (s t x r)

/-- A time derivative of the actual auxiliary derivative of g. -/
theorem linearized :
    HasDerivAt (fun u => deriv (g T u x) r)
      (Q T t x r * iteratedDeriv 2 (g T t x) r -
        iteratedDeriv 4 (g T t x) r / 12 -
        iteratedDeriv 2 (fun v => g T t v r) x) t := by
  refine ((U_time T ht x r).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with u hu using (g_auxiliary T hu x r).deriv
  rw [g_second T ht x,g_fourth T ht x r,iteratedDeriv_succ,iteratedDeriv_one,
    (second_position T ht x r).deriv,Q,rho,p₂,U]
  have ha := a_pos ht
  field_simp
  ring

theorem linearized_equation :
    deriv (fun u => deriv (g T u x) r) t +
      iteratedDeriv 4 (g T t x) r / 12 -
      Q T t x r * iteratedDeriv 2 (g T t x) r +
      iteratedDeriv 2 (fun v => g T t v r) x = 0 := by
  rw [(linearized T ht x r).deriv]
  ring

end Kpz.Profile.Painleve.Evolution
