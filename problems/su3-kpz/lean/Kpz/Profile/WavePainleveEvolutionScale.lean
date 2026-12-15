module

public import Kpz.Profile.WavePainleveEvolutionEdge

/-!
# Returning to physical time and position

The edge length scale is the cube root of time. The position enters
through the signed tilt, and the auxiliary coordinate is translated
by the mean before dividing out this length scale.
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.Painleve.Evolution

/-- The length scale in the auxiliary coordinate. -/
def a (t : ℝ) := t ^ (1/3:ℝ)

/-- The signed spatial tilt. -/
def y (t x : ℝ) := x/(2*(a t)^2)

/-- The edge variable after centering the auxiliary law. -/
def s (t x r : ℝ) := r/a t+(y t x)^2

variable {t : ℝ} (x r : ℝ)

lemma a_pos (ht : 0 < t) : 0 < a t := Real.rpow_pos_of_pos ht _

lemma a_cube (ht : 0 < t) : a t ^ 3 = t := by
  rw [a,← Real.rpow_mul_natCast ht.le]
  norm_num

lemma a_time (ht : 0 < t) : HasDerivAt a (1/(3*(a t)^2)) t := by
  refine (Real.hasDerivAt_rpow_const (p:=(1/3:ℝ)) (Or.inl ht.ne')).congr_deriv ?_
  rw [Real.rpow_sub_one ht.ne']
  change 1/3*(a t/t) = _
  have ha := a_pos ht
  field_simp
  exact a_cube ht

lemma y_time (ht : 0 < t) : HasDerivAt (fun u => y u x) (-2*y t x/(3*(a t)^3)) t := by
  have ha := a_pos ht
  refine ((hasDerivAt_const t x).div (((a_time ht).pow 2).const_mul 2)
    (show 2*a t^2 ≠ 0 by positivity)).congr_deriv ?_
  simp only [y,Pi.pow_apply]
  field_simp
  ring

lemma s_time (ht : 0 < t) : HasDerivAt (fun u => s u x r)
    (-(s t x r+3*(y t x)^2)/(3*(a t)^3)) t := by
  have ha := a_pos ht
  have hd := (hasDerivAt_const t r).div (a_time ht) ha.ne'
  refine (hd.add ((y_time x ht).pow 2)).congr_deriv ?_
  unfold s
  field_simp
  ring

lemma y_position (t : ℝ) : HasDerivAt (y t) (1/(2*(a t)^2)) x :=
  (hasDerivAt_id' x).div_const _

lemma s_position (ht : 0 < t) : HasDerivAt (fun v => s t v r) (y t x/(a t)^2) x := by
  have ha := a_pos ht
  refine (((y_position x t).pow 2).const_add (r/a t)).congr_deriv ?_
  field_simp
  ring

lemma s_auxiliary (t : ℝ) : HasDerivAt (s t x) (1/a t) r :=
  ((hasDerivAt_id' r).div_const _).add_const _

variable (T : Tilt)

/-- The primitive of the distribution function. -/
def g (t x r : ℝ) := a t*T.G |y t x| (s t x r)

/-- The distribution function of the rescaled Schur coordinate. -/
def U (t x r : ℝ) := T.P |y t x| (s t x r)

/-- The density in the auxiliary coordinate. -/
def rho (t x r : ℝ) := T.p |y t x| (s t x r)/a t

/-- The coefficient fixed by the scalar Painlevé solution. -/
def Q (t x r : ℝ) := T.q (s t x r)^2/(a t)^2

end Kpz.Profile.Painleve.Evolution
