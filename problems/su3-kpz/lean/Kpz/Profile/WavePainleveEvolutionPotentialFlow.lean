module

public import Kpz.Profile.WavePainleveEvolutionScale

/-!
# The scalar potential

The similarity solution of modified KdV determines the coefficient
in the equation for the distribution function. The spatial offset
enters by a translation of its argument.
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.Painleve.Evolution

variable (T : Tilt) {t : ℝ} (ht : 0 < t) (z : ℝ)

def u (t z : ℝ) := T.q (z/a t)/a t

include ht

theorem u_time : HasDerivAt (fun w => u T w z)
    (-(T.q (z/a t) + (z/a t)*T.v (z/a t))/(3*(a t)^4)) t := by
  have ha := a_pos ht
  have hd := (hasDerivAt_const t z).div (a_time ht) ha.ne'
  have hq := (T.scalar.first (z/a t)).comp t hd
  refine (hq.div (a_time ht) ha.ne').congr_deriv ?_
  simp only [Function.comp_apply,Pi.div_apply]
  field_simp
  ring

theorem u_first : HasDerivAt (u T t) (T.v (z/a t)/(a t)^2) z := by
  have ha := a_pos ht
  have hq := (T.scalar.first (z/a t)).comp z ((hasDerivAt_id' z).div_const (a t))
  refine (hq.div_const (a t)).congr_deriv ?_
  field_simp

theorem u_second : HasDerivAt (deriv (u T t))
    (((z/a t)*T.q (z/a t) + 2*T.q (z/a t)^3)/(a t)^3) z := by
  rw [show deriv (u T t) = (fun b => T.v (b/a t)/(a t)^2) from
    funext (fun b => (u_first T ht b).deriv)]
  have ha := a_pos ht
  have hv := (T.scalar.second (z/a t)).comp z ((hasDerivAt_id' z).div_const (a t))
  refine (hv.div_const ((a t)^2)).congr_deriv ?_
  field_simp

theorem u_third : HasDerivAt (iteratedDeriv 2 (u T t))
    ((T.q (z/a t) + (z/a t)*T.v (z/a t) +
      6*T.q (z/a t)^2*T.v (z/a t))/(a t)^4) z := by
  rw [iteratedDeriv_succ,iteratedDeriv_one,
    show deriv (deriv (u T t)) =
      (fun b => ((b/a t)*T.q (b/a t) + 2*T.q (b/a t)^3)/(a t)^3) from
      funext (fun b => (u_second T ht b).deriv)]
  have ha := a_pos ht
  have hz := (hasDerivAt_id' z).div_const (a t)
  have hq := (T.scalar.first (z/a t)).comp z hz
  have hd := (hz.mul hq).add ((hq.pow 3).const_mul 2)
  refine (hd.div_const ((a t)^3)).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp
  ring

theorem modified_KdV :
    3*deriv (fun w => u T w z) t + iteratedDeriv 3 (u T t) z -
      6*(u T t z)^2*deriv (u T t) z = 0 := by
  rw [(u_time T ht z).deriv,iteratedDeriv_succ,(u_third T ht z).deriv,
    (u_first T ht z).deriv,u]
  have ha := a_pos ht
  field_simp
  ring

theorem potential_shift (x r : ℝ) :
    Q T t x r = (u T t (r+x^2/(4*t)))^2 := by
  have ha := a_pos ht
  have hs : s t x r = (r+x^2/(4*t))/a t := by
    have hi : x^2/(4*t) = x^2/(4*(a t)^3) := by rw [a_cube ht]
    rw [hi,s,y]
    field_simp
    ring
  rw [Q,hs,u,div_pow]

end Kpz.Profile.Painleve.Evolution
