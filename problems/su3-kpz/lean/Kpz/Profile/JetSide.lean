import Kpz.Profile.JetScale

/-!
# Differentiating at the centre of the strip

The derivative can be taken on the density. In particular its
existence in this representation does not require a bound for the
derivative of the input on the two horizontal lines.
-/
noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet
open Complex
open scoped Topology Interval

namespace Strip


variable {f : ℂ → ℂ} {t C : ℝ}

lemma density_zero (t x : ℝ) : density 0 t x = strip (x/t) / t := by
  simp [density,initial]

lemma density_one (t x : ℝ) : density 1 t x = initial 1 (x/t) / t / t := by
  simp [density]

lemma density_deriv (t x y : ℝ) :
    HasDerivAt (fun u => density 0 t (y-u)) (density 1 t (y-x)) x := by
  simp_rw [density_zero,density_one]
  have hh := (Cauchy.deriv_strip ((y-x)/t)).comp x
    (((hasDerivAt_id' x).const_sub y).div_const t)
  exact (hh.div_const t).congr_deriv (by ring)

lemma density_cont (j : Fin 2) (t : ℝ) : Continuous (density j t) := by
  have ht : Continuous (initial j) := by
    unfold initial
    split
    · exact Cauchy.strip_cont
    · simp only [Real.tanh_eq_sinh_div_cosh]
      exact (continuous_const.mul ((Real.continuous_sinh.comp (continuous_const.mul continuous_id')).div
        (Real.continuous_cosh.comp (continuous_const.mul continuous_id'))
        (fun x => (Real.cosh_pos _).ne'))).mul Cauchy.strip_cont
  exact ((ht.comp (continuous_id'.div_const t)).div_const t).div_const _

lemma density_envelope (j : Fin 2) (ht : 0 < t) (ht' : t ≤ 1) (x : ℝ) :
    |density j t x| ≤ π/t/t * strip (x/t) := by
  rw [density,abs_div,abs_div,abs_of_pos ht]
  calc
    _ ≤ π * strip (x/t) / t / t := by
      have ha : t ≤ |if j = 0 then 1 else t| := by split <;> simp [abs_of_pos ht, ht']
      have hp := initial_abs j (x/t)
      have hi := strip_pos (x/t)
      gcongr
    _ = _ := by ring

lemma density_weighted (j : Fin 2) (ht : 0 < t) (ht' : t ≤ 1) {x : ℝ}
    (hx : |x| ≤ 1) (y : ℝ) :
    |density j t (y-x)| * Real.exp |y| ≤
      π/t/t * Real.exp π * (1/(1+|y|)^2) := by
  have hw : |y| ≤ |(y-x)/t|+1 := by
    rw [abs_div, abs_of_pos ht]
    have ha := abs_sub_abs_le_abs_sub y x
    have hb : |y-x| ≤ |y-x|/t := le_div_self (abs_nonneg _) ht ht'
    linarith
  refine (mul_le_mul_of_nonneg_right (density_envelope j ht ht' _) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [strip, inv_mul_le_iff₀ (mul_pos (by norm_num) (Real.cosh_pos _)), ← mul_assoc]
  have hh : Real.exp (π*|y|) ≤ 2 * Real.cosh (π*((y-x)/t)) * Real.exp π := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (strip_lower _) (Real.exp_pos _).le)
    rw [←Real.exp_add,Real.exp_le_exp]
    nlinarith [Real.pi_pos]
  calc
    _ = ((1+|y|)^2 * Real.exp |y|) * (1/(1+|y|)^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((fast y).trans hh) (by positivity)

variable (h : Bounds f t C)
include h

lemma Bounds.sides_cont : Continuous (sides f t) := by
  have hc (y : ℝ) (hy : |y| ≤ t/2) : Continuous (fun x => f (edge x y)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (h.regular (edge x y) (by simpa using hy)).continuousAt.comp
      (f := fun u => edge u y) (show ContinuousAt (fun u => edge u y) x by unfold edge; fun_prop)
  have ht := h.pos
  exact Complex.continuous_re.comp (Continuous.add
    (hc (-t/2) (by rw [neg_div,abs_neg,abs_of_pos (by positivity)]))
    (hc (t/2) (by rw [abs_of_pos (by positivity)])))

lemma Bounds.side_bound (y : ℝ) :
    |sides f t y| ≤ 2*C * Real.exp |y| := by
  have ht := h.pos
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  have hm := h.upper (edge y (-t/2)) (by rw [edge_im,neg_div,abs_neg,abs_of_pos (by positivity)])
  have hp := h.upper (edge y (t/2)) (by rw [edge_im,abs_of_pos (by positivity)])
  rw [edge_re] at hm hp
  linarith

lemma Bounds.majorant (j : Fin 2) {x : ℝ} (hx : |x| ≤ 1) (y : ℝ) :
    ‖density j t (y-x) * sides f t y‖ ≤
      (2*C * (π/t/t * Real.exp π)) * (1/(1+|y|)^2) := by
  rw [Real.norm_eq_abs,abs_mul,mul_assoc (2*C)]
  refine (mul_le_mul_of_nonneg_left (h.side_bound _) (abs_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (density_weighted j h.pos h.le hx y)
    (mul_nonneg (by norm_num) h.nonneg)


lemma Bounds.leg_int (j : Fin 2) (x : ℝ) (hx : |x| ≤ 1) :
    Integrable (fun y => density j t (y-x) * sides f t y) :=
  ((cauchy_kernel (show (0:ℝ)<1 by norm_num)).1.const_mul _).mono'
    ((((density_cont j t).comp (continuous_id'.sub continuous_const)).mul
      h.sides_cont).measurable.aestronglyMeasurable)
    (.of_forall fun y => h.majorant j hx y)

theorem Bounds.derivative :
    HasDerivAt (fun x : ℝ => (f x).re) (∫ y, density 1 t y * sides f t y) 0 := by
  have hint := ((cauchy_kernel (show (0:ℝ)<1 by norm_num)).1.const_mul
    (2*C * (π/t/t * Real.exp π)))
  have hopen : {x : ℝ | |x| ≤ 1} ∈ 𝓝 (0:ℝ) :=
    (continuous_abs.continuousAt.eventually (ge_mem_nhds (by norm_num : |(0:ℝ)| < 1)))
  have hnear : ∀ᶠ x : ℝ in 𝓝 0, |x| ≤ 1 := hopen
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (𝕜 := ℝ) (x₀ := 0) (s := {x : ℝ | |x| ≤ 1})
    (F := fun x y => density 0 t (y-x) * sides f t y)
    (F' := fun x y => density 1 t (y-x) * sides f t y)
    (bound := fun y => (2*C * (π/t/t * Real.exp π)) * (1/(1+|y|)^2))
    hopen (hnear.mono fun x hx => (h.leg_int 0 x hx).aestronglyMeasurable)
    (h.leg_int 0 0 (by norm_num)) (h.leg_int 1 0 (by norm_num)).aestronglyMeasurable
    (.of_forall fun y x hx => h.majorant 1 hx y)
    hint (.of_forall fun y x _ => (density_deriv t x y).mul_const _)
  simpa only [funext h.extension,sub_zero] using hdiff.2


end Strip
end Kpz.Profile.Cut.Jet
