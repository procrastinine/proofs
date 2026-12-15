module

public import Kpz.Profile.WavePainleveEvolutionPotential

/-!
# Spatial evolution of the primitive

The departure from heat flow is the derivative of a nonnegative
quantity on the positive half-line. The same ordering of the two
coordinates selects the positive square root in the first-order
spatial equation.
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.Painleve.Evolution

variable (T : Tilt) {t : ℝ} (ht : 0 < t) (x r : ℝ)

/-- The part of the half-density left after subtracting the spatial slope. -/
def h (t x r : ℝ) := rho T t x r/2 - deriv (fun v => g T t v r) x

include ht

theorem U_position : HasDerivAt (fun v => U T t v r)
    ((T.v (s t x r)*D T (y t x) (s t x r) +
      y t x*T.p |y t x| (s t x r))/(2*(a t)^2)) x := by
  refine (along_P T (y_position x t) (s_position x r ht)).congr_deriv ?_
  have ha := a_pos ht
  field_simp
  ring

theorem mixed_position :
    HasDerivAt (fun u => deriv (fun v => g T t v u) x)
      (deriv (fun v => U T t v r) x) r := by
  rw [(U_position T ht x r).deriv,
    show (fun u => deriv (fun v => g T t v u) x) =
      (fun u => R T (y t x) (s t x u)/(2*a t)) from
      funext (fun u => (g_position T ht x u).deriv)]
  have he := (edge_R T (y t x) (s t x r)).comp r (s_auxiliary x r t)
  refine (he.div_const (2*a t)).congr_deriv ?_
  have ha := a_pos ht
  field_simp

theorem heat :
    deriv (fun v => U T t v r) x =
      iteratedDeriv 2 (U T t x) r / 2 - deriv (h T t x) r := by
  have hd : HasDerivAt (h T t x)
      (p₁ T (y t x) (s t x r) / (a t)^2 / 2 - deriv (fun v => U T t v r) x) r :=
    ((rho_auxiliary T ht x r).div_const 2).sub (mixed_position T ht x r)
  rw [hd.deriv,iteratedDeriv_succ',iteratedDeriv_one,
    show deriv (U T t x) = rho T t x from funext (fun u => (U_auxiliary T x u t).deriv),
    (rho_auxiliary T ht x r).deriv]
  ring

variable {x}

theorem position_nonnegative (hx : 0 ≤ x) :
    0 ≤ deriv (fun v => g T t v r) x := by
  have ha := a_pos ht
  have hy : 0 ≤ y t x := by unfold y; positivity
  have hp := T.pair hy
  rw [(g_position T ht x r).deriv,R,D_nonneg_tilt T hy]
  exact div_nonneg (mul_nonneg (T.scalar.positive _).le (sub_nonneg.mpr
    (pow_le_pow_left₀ (hp.right _) (hp.ordered T.scalar hy _) 2))) (by positivity)

theorem h_value (hx : 0 ≤ x) :
    h T t x r = T.q (s t x r)*T.Y (y t x) (s t x r)^2/a t := by
  have ha := a_pos ht
  have hy : 0 ≤ y t x := by unfold y; positivity
  rw [h,(g_position T ht x r).deriv,rho,abs_of_nonneg hy,Tilt.p,R,D_nonneg_tilt T hy]
  field_simp
  ring

theorem h_bounds (hx : 0 ≤ x) : 0 ≤ h T t x r ∧ h T t x r ≤ rho T t x r/2 := by
  constructor
  · rw [h_value T ht r hx]
    exact div_nonneg (mul_nonneg (T.scalar.positive _).le (sq_nonneg _)) (a_pos ht).le
  exact sub_le_self _ (position_nonnegative T ht r hx)

theorem spatial_equation (hx : 0 ≤ x) :
    2 * deriv (fun v => g T t v r) x =
      Real.sqrt ((iteratedDeriv 2 (g T t x) r)^2 -
        4 * Q T t x r * (deriv (g T t x) r)^2) := by
  rw [g_first T ht x,g_second T ht x]
  have hs := pair_square T ht x r
  rw [show (rho T t x r)^2 - 4 * Q T t x r * (U T t x r)^2 =
    (2 * deriv (fun v => g T t v r) x)^2 by linear_combination 4 * hs]
  exact (Real.sqrt_sq (mul_nonneg (by norm_num) (position_nonnegative T ht r hx))).symm

end Kpz.Profile.Painleve.Evolution
