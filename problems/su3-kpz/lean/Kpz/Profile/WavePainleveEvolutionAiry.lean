module

public import Kpz.Profile.WavePainleveEvolutionScale

/-!
# The evolution of the distribution function

At each fixed position, the edge density gives the auxiliary derivative.
The time derivative includes the changes of both the tilt and the centering.
Together these derivatives give a linear third-order equation in divergence
form with coefficient determined by the scalar solution.
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.Painleve.Evolution

variable (T : Tilt) {t : ℝ} (ht : 0 < t) (x r : ℝ)

include ht

theorem g_auxiliary : HasDerivAt (g T t x) (U T t x r) r := by
  have h := ((edge_G T (y t x) (s t x r)).comp r (s_auxiliary x r t)).const_mul (a t)
  refine h.congr_deriv ?_
  have ha := a_pos ht
  unfold U
  field_simp

omit ht in
theorem U_auxiliary (t : ℝ) : HasDerivAt (U T t x) (rho T t x r) r := by
  refine ((edge_P T (y t x) (s t x r)).comp r (s_auxiliary x r t)).congr_deriv ?_
  rw [rho,← mul_div_assoc,mul_one]

theorem rho_auxiliary : HasDerivAt (rho T t x)
    (p₁ T (y t x) (s t x r)/(a t)^2) r := by
  have h := (edge_p T (y t x) (s t x r)).comp r (s_auxiliary x r t)
  refine (h.div_const (a t)).congr_deriv ?_
  have ha := a_pos ht
  field_simp

theorem second_rho : HasDerivAt (deriv (rho T t x))
    (p₂ T (y t x) (s t x r)/(a t)^3) r := by
  rw [show deriv (rho T t x) = (fun u => p₁ T (y t x) (s t x u)/(a t)^2) from
    funext (fun u => (rho_auxiliary T ht x u).deriv)]
  have h := (edge_p₁ T (y t x) (s t x r)).comp r (s_auxiliary x r t)
  refine (h.div_const ((a t)^2)).congr_deriv ?_
  have ha := a_pos ht
  field_simp

theorem third_U : iteratedDeriv 3 (U T t x) r = p₂ T (y t x) (s t x r)/(a t)^3 := by
  have h : deriv (U T t x) = rho T t x :=
    funext (fun u => (U_auxiliary T x u t).deriv)
  rw [iteratedDeriv_succ',h,iteratedDeriv_succ,iteratedDeriv_one]
  exact (second_rho T ht x r).deriv

theorem potential_product : HasDerivAt (fun z => Q T t x z * U T t x z)
    ((2*T.q (s t x r)*T.v (s t x r)*U T t x r +
      T.q (s t x r)^2*T.p |y t x| (s t x r))/(a t)^3) r := by
  have h := (T.scalar.first (s t x r)).comp r (s_auxiliary x r t)
  refine ((((h.pow 2).div_const ((a t)^2)).mul (U_auxiliary T x r t))).congr_deriv ?_
  have ha := a_pos ht
  simp only [rho,Function.comp_apply,Pi.pow_apply]
  field_simp
  ring

theorem U_time : HasDerivAt (fun u => U T u x r)
    (-((s t x r+(y t x)^2)*T.p |y t x| (s t x r) +
      2*y t x*T.v (s t x r)*D T (y t x) (s t x r))/(3*(a t)^3)) t := by
  refine (along_P T (y_time x ht) (s_time x r ht)).congr_deriv ?_
  have ha := a_pos ht
  field_simp
  ring

/-- The physical-time equation, including the derivative of the flux. -/
theorem airy : HasDerivAt (fun u => U T u x r)
    (2 * deriv (fun z => Q T t x z * U T t x z) r -
      iteratedDeriv 3 (U T t x) r / 3) t := by
  refine (U_time T ht x r).congr_deriv ?_
  rw [(potential_product T ht x r).deriv,third_U T ht x r,p₂,U]
  have ha := a_pos ht
  field_simp
  ring

theorem airy_equation :
    deriv (fun u => U T u x r) t + iteratedDeriv 3 (U T t x) r / 3 =
      2 * deriv (fun z => Q T t x z * U T t x z) r := by
  rw [(airy T ht x r).deriv,sub_add_cancel]

end Kpz.Profile.Painleve.Evolution
