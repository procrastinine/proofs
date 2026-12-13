import Kpz.Profile.JetMean
import Kpz.Profile.JetReciprocity

/-!
# The Cauchy densities on the rapidity axis

The two translates of a Cauchy pole on the boundary of the strip
have neighbouring widths. Their common harmonic extension at the
centre recovers the original width. At the smallest width a boundary
pole contributes a point mass.
-/
noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet
open Scatter.Cell

open scoped Topology

namespace Cauchy

variable {b u v : ℝ}


def law (b u : ℝ) := (b/2) / (π * denominator b u)

def slopeLaw (b u : ℝ) := law b u * (2*u/denominator b u)

lemma law_pos (hb : 0 < b) (u : ℝ) : 0 < law b u := by
  have h := denominator_pos hb u
  unfold law
  positivity

lemma law_continuous (hb : 0 < b) : Continuous (law b) := by
  have h (u : ℝ) := mul_ne_zero Real.pi_ne_zero (denominator_pos hb u).ne'
  exact continuous_const.div (continuous_const.mul
    ((continuous_id'.pow 2).add continuous_const)) h

lemma law_bound (hb : 0 < b) (u : ℝ) : |law b u| ≤ 2 / (π * b) := by
  rw [abs_of_pos (law_pos hb u),law,div_le_div_iff₀
    (mul_pos Real.pi_pos (denominator_pos hb u)) (by positivity)]
  unfold denominator
  linarith [mul_nonneg Real.pi_pos.le (sq_nonneg u)]

lemma size (hb : 0 < b) :
    Integrable (law b) ∧ (∫ x, law b x) = 1 := by
  have h : law b = fun x => 2/(π*b) * (1+((2/b)*x)^2)⁻¹ := by
    funext x
    rw [law,denominator]
    field_simp
    ring
  rw [h]
  refine ⟨(integrable_inv_one_add_mul_sq (by positivity : 2/b ≠ 0)).const_mul _,?_⟩
  rw [integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_of_pos (by positivity : 0<2/b)]
  field_simp

lemma deriv (hb : 0 < b) (u : ℝ) : HasDerivAt (law b) (-slopeLaw b u) u := by
  have hd : HasDerivAt (denominator b) (2*u) u :=
    (((hasDerivAt_id' u).pow 2).add_const (b^2/4)).congr_deriv (by norm_num)
  have hn := (denominator_pos hb u).ne'
  unfold law
  refine ((hasDerivAt_const u (b/2)).div (hd.const_mul π)
    (mul_ne_zero Real.pi_ne_zero hn)).congr_deriv ?_
  unfold slopeLaw law
  field_simp
  ring

lemma slopeLaw_bound (hb : 0 < b) (u : ℝ) : |slopeLaw b u| ≤ 2/b * law b u := by
  have hl := law_pos hb u
  rw [slopeLaw,abs_mul,abs_of_pos hl, mul_comm _ (law b u)]
  refine mul_le_mul_of_nonneg_left ?_ hl.le
  rw [abs_div,abs_of_pos (denominator_pos hb u),abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),div_le_div_iff₀ (denominator_pos hb u) hb]
  unfold denominator
  nlinarith [sq_nonneg (|u|-b/2),sq_abs u]

lemma slopeLaw_int (hb : 0 < b) : Integrable (slopeLaw b) :=
  ((size hb).1.const_mul (2/b)).mono'
    (Measurable.aestronglyMeasurable (by unfold slopeLaw law denominator; fun_prop))
    (.of_forall fun x => (Real.norm_eq_abs _).le.trans (slopeLaw_bound hb x))

open Complex Strip

def pole (b u : ℝ) (z : ℂ) : ℂ := (π * ((b:ℂ)/2 + (((u:ℂ)+z) * I)))⁻¹

lemma pole_den (b u : ℝ) (z : ℂ) :
    (π * ((b:ℂ)/2 + (((u:ℂ)+z) * I))).re = π*(b/2-z.im) := by
  simp [sub_eq_add_neg]

lemma pole_ne (hb : 1 < b) (u : ℝ) {z : ℂ} (hz : inside z) :
    π * ((b:ℂ)/2 + (((u:ℂ)+z) * I)) ≠ 0 := by
  intro h
  have h0 := congrArg Complex.re h
  rw [pole_den,zero_re] at h0
  have h1 := (abs_le.mp hz).2
  exact (mul_pos Real.pi_pos (show 0 < b/2-z.im by linarith)).ne' h0

lemma pole_analytic (hb : 1 < b) (u : ℝ) (z : ℂ) (hz : inside z) :
    AnalyticAt ℂ (pole b u) z := by
  unfold pole
  exact AnalyticAt.inv (by fun_prop) (pole_ne hb u hz)

lemma pole_growth (hb : 1 < b) (u : ℝ) : Growth (pole b u) (π*((b-1)/2))⁻¹ := by
  intro z hz
  have h0 : 0 < π*((b-1)/2) := by have := Real.pi_pos; exact mul_pos this (by linarith)
  have h1 := (abs_le.mp hz).2
  rw [pole,norm_inv]
  refine le_trans ?_ (le_mul_of_one_le_right (inv_nonneg.mpr h0.le)
    (Real.one_le_exp_iff.mpr (abs_nonneg _)))
  refine (inv_le_inv₀ (norm_pos_iff.mpr (pole_ne hb u hz)) h0).mpr ?_
  refine le_trans ?_ (re_le_norm _)
  rw [pole_den]
  apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
  linarith

lemma pole_re (b u x y : ℝ) : (pole b u (edge x y)).re = law (b-2*y) (u+x) := by
  rw [pole,mul_inv,← ofReal_inv, re_ofReal_mul, Complex.inv_re, normSq_apply]
  simp only [add_re, add_im, edge_re, edge_im, mul_I_re, mul_I_im, ofReal_re, ofReal_im,
    div_ofNat_re,div_ofNat_im,zero_div,zero_add]
  unfold law denominator
  rw [show b / 2 + -y = (b - 2 * y)/2 by ring, show
    (b - 2 * y)/2 * ((b - 2 * y)/2) + (u+x)*(u+x) = (u+x)^2+(b-2*y)^2/4 by ring]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring


lemma value_re (hb : 1 < b) (u : ℝ) {y : ℝ} (hy : |y| ≤ 1/2) :
    (value (pole b u) y).re = extend (law (b-2*y)) u := by
  have hi := edge_integrable (pole_analytic hb u) (pole_growth hb u) hy
  have hr : (value (pole b u) y).re = ∫ x, ((strip x:ℂ) * pole b u (edge x y)).re :=
    (integral_re hi).symm
  rw [hr,extend,
    ←integral_add_left_eq_self (fun v => strip (u-v) * law (b-2*y) v) u]
  apply integral_congr_ae
  filter_upwards with x
  rw [re_ofReal_mul,pole_re,show u-(u+x) = -x by ring,
    show strip (-x) = strip x by simp [strip,Real.cosh_neg]]

theorem recover (hb : 1 < b) (u : ℝ) :
    law b u = extend (law (b+1)) u + extend (law (b-1)) u := by
  have h := congrArg Complex.re (closed (pole_analytic hb u) (pole_growth hb u))
  rw [Complex.add_re,value_re hb _ (by norm_num),value_re hb _ (by norm_num),
    show b-2*(-1/2)=b+1 by ring,show b-2*(1/2)=b-1 by ring] at h
  have h0 := pole_re b u 0 0
  simpa [edge] using h0.symm.trans (by simpa [edge] using h.symm :
    (pole b u (edge 0 0)).re = extend (law (b+1)) u + extend (law (b-1)) u)


end Cauchy
end Kpz.Profile.Cut.Jet
