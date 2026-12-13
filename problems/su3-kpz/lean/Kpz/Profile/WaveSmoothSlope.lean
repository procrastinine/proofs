import Kpz.Profile.WaveSmoothKernel

/-!
# Stability of the strip densities under dilation

When one moves away from the origin, the hyperbolic cosine increases.
This gives a common envelope for the derivatives of both initial
profiles along the dilation from x to x/t.
-/

noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet.Strip

variable {x t : ℝ}

lemma strip_mul_le (x : ℝ) {r : ℝ} (hr : 1 ≤ r) : strip (x*r) ≤ strip x := by
  unfold strip
  apply inv_anti₀ (mul_pos (by norm_num) (cosh_pos _))
  refine mul_le_mul_of_nonneg_left (cosh_le_cosh.mpr ?_) (by norm_num)
  rw [← mul_assoc,abs_mul (π*x) r]
  exact le_mul_of_one_le_right (abs_nonneg _) (hr.trans (le_abs_self _))

lemma initial_slope (j : Fin 2) (x : ℝ) : ∃ a : ℝ, HasDerivAt (initial j) a x ∧
    |a| ≤ 2*π^2*strip x := by
  have h := Cauchy.deriv_strip x
  have hs := strip_pos x
  by_cases hj : j = 0
  · subst j
    rw [show initial 0 = strip by funext y; simp [initial]]
    refine ⟨-initial 1 x,h,?_⟩
    rw [abs_neg]
    exact (initial_abs 1 x).trans (mul_le_mul_of_nonneg_right
      (by nlinarith [pi_gt_three]) hs.le)
  have hu := cosh_pos (π*x)
  have h₀ := (hasDerivAt_id' x).const_mul π
  have h₁ : HasDerivAt (fun y => tanh (π*y)) (π/cosh (π*x)^2) x := by
    simp only [tanh_eq_sinh_div_cosh]
    refine (h₀.sinh.div h₀.cosh hu.ne').congr_deriv ?_
    have he := cosh_sq_sub_sinh_sq (π*x)
    congr 1
    nlinarith [congrArg (fun z => π*z) he]
  have h₂ := (h₁.const_mul π).mul h
  have h₃ : |π*(π/cosh (π*x)^2)| ≤ π^2 := by
    rw [abs_of_pos (by positivity : 0 < π*(π/cosh (π*x)^2)),sq π]
    exact mul_le_mul_of_nonneg_left (div_le_self pi_pos.le (one_le_pow₀ (one_le_cosh _))) pi_pos.le
  have h₄ : |π*tanh (π*x)| ≤ π := by
    rw [abs_mul,abs_of_pos pi_pos]
    exact mul_le_of_le_one_right pi_pos.le (abs_tanh_lt_one _).le
  rw [show initial j = (fun y => π*tanh (π*y))*strip by funext y; simp [initial,hj]]
  refine ⟨_,h₂,?_⟩
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul _ (-initial 1 x),abs_neg,abs_of_pos hs]
  exact (add_le_add (mul_le_mul_of_nonneg_right h₃ hs.le)
    (mul_le_mul h₄ (initial_abs 1 x) (abs_nonneg _) pi_pos.le)).trans_eq (by ring)

lemma initial_dilation (j : Fin 2) (ht : 1/2 ≤ t) (ht' : t ≤ 1) (x : ℝ) :
    |initial j (x/t) - initial j x| ≤ (2*π^2*strip x*|x|)*(2*(1-t)) := by
  have hp : 0 < t := by linarith
  have ht₁ : 1 ≤ t⁻¹ := by rw [inv_eq_one_div]; exact (le_div_iff₀ hp).mpr (by linarith)
  let I := Icc 1 t⁻¹
  let f := fun r => initial j (x*r)
  have hd (r : ℝ) : HasDerivAt f (deriv (initial j) (x*r)*x) r := by
    obtain ⟨a,ha,_⟩ := initial_slope j (x*r)
    rw [ha.deriv]
    simpa only [Function.comp_def,mul_one] using ha.comp r ((hasDerivAt_id' r).const_mul x)
  have hb (r : ℝ) (hr : r ∈ I) : ‖deriv (initial j) (x*r)*x‖ ≤ 2*π^2*strip x*|x| := by
    obtain ⟨a,ha,h⟩ := initial_slope j (x*r)
    rw [ha.deriv,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_right (h.trans
      (mul_le_mul_of_nonneg_left (strip_mul_le x hr.1) (by positivity))) (abs_nonneg _)
  have h := (convex_Icc 1 t⁻¹).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun r => deriv (initial j) (x*r)*x) (fun r _ => (hd r).hasDerivWithinAt) hb
    (left_mem_Icc.mpr ht₁) (right_mem_Icc.mpr ht₁)
  simp only [f,Real.norm_eq_abs,mul_one,← div_eq_mul_inv,abs_of_nonneg (sub_nonneg.mpr ht₁)] at h
  have hs := strip_pos x
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [inv_eq_one_div,sub_le_iff_le_add,div_le_iff₀ hp]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht')]

end Kpz.Profile.Cut.Jet.Strip
