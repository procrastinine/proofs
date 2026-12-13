import Kpz.Profile.JetKernel

/-!
# Harmonic extension from an interior pair of rapidity lines

Here t is the separation of the lines. Translating and dilating the
contour identity gives the real part on their common axis.
-/
noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet
open Complex
open scoped Topology Interval

namespace Strip


structure Bounds (f : ℂ → ℂ) (t C : ℝ) : Prop where
  pos : 0 < t
  le : t ≤ 1
  nonneg : 0 ≤ C
  regular : ∀ z : ℂ, |z.im| ≤ t/2 → AnalyticAt ℂ f z
  upper : ∀ z : ℂ, |z.im| ≤ t/2 → ‖f z‖ ≤ C * Real.exp |z.re|

def density (j : Fin 2) (t x : ℝ) :=
  initial j (x/t) / t / (if j = 0 then 1 else t)

def sides (f : ℂ → ℂ) (t u : ℝ) :=
  (f (edge u (-t/2)) + f (edge u (t/2))).re

variable {f : ℂ → ℂ} {t C : ℝ} (h : Bounds f t C)

lemma scaled_im (ht : 0 < t) (x : ℝ) {z : ℂ} (hz : inside z) :
    |((x:ℂ) + t*z).im| ≤ t/2 := by
  simp only [add_im, ofReal_im, im_ofReal_mul, zero_add,abs_mul,abs_of_pos ht]
  unfold inside at hz
  nlinarith

include h

lemma Bounds.regular_scaled (x : ℝ) :
    ∀ z : ℂ, inside z → AnalyticAt ℂ (fun w => f (x+t*w)) z := by
  intro z hz
  exact (h.regular _ (scaled_im h.pos x hz)).comp (f := fun w : ℂ => x+t*w) (by fun_prop)

lemma Bounds.growth_scaled (x : ℝ) :
    Growth (fun w => f (x+t*w)) (C * Real.exp |x|) := by
  intro z hz
  refine (h.upper _ (scaled_im h.pos x hz)).trans ?_
  rw [add_re,ofReal_re,re_ofReal_mul,mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ h.nonneg
  refine Real.exp_le_exp.mpr ((abs_add_le _ _).trans ?_)
  rw [abs_mul,abs_of_pos h.pos]
  exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) h.le) _

lemma Bounds.real_scaled (x : ℝ) :
    (∫ y, strip y * sides f t (x+t*y)) = (f x).re := by
  have ha := h.regular_scaled x
  have hg := h.growth_scaled x
  let g := fun z : ℂ => f (x+t*z)
  have hi : Integrable (fun y => (strip y:ℂ) * (g (edge y (-1/2)) + g (edge y (1/2)))) := by
    simp_rw [mul_add]
    exact (edge_integrable ha hg (by norm_num)).add (edge_integrable ha hg (by norm_num))
  have he : (∫ y, ((strip y:ℂ) * (g (edge y (-1/2)) + g (edge y (1/2)))).re) = (g 0).re :=
    (integral_re hi).trans (congrArg Complex.re (mean ha hg))
  have hn (y : ℝ) : (x:ℂ)+t*edge y (-1/2) = edge (x+t*y) (-t/2) := by
    unfold edge; push_cast; ring
  have hp (y : ℝ) : (x:ℂ)+t*edge y (1/2) = edge (x+t*y) (t/2) := by
    unfold edge; push_cast; ring
  simpa only [g,hn,hp,re_ofReal_mul,mul_zero,add_zero,sides] using he

lemma Bounds.extension (x : ℝ) :
    (∫ y, density 0 t (y-x) * sides f t y) = (f x).re := by
  rw [← integral_add_left_eq_self (fun y => density 0 t (y-x) * sides f t y) x]
  simp only [density,initial,ite_true,div_one,add_sub_cancel_left]
  have hs := Measure.integral_comp_mul_left (fun y => strip (y/t) * sides f t (x+y)) t
  simp only [mul_div_cancel_left₀ _ h.pos.ne',smul_eq_mul,abs_of_pos (inv_pos.mpr h.pos)] at hs
  rw [← h.real_scaled x,hs]
  simp_rw [div_eq_inv_mul, mul_assoc,integral_const_mul]

end Strip
end Kpz.Profile.Cut.Jet
