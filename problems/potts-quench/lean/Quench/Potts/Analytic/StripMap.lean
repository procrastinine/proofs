module

public import Quench.Potts.Analytic.StripSine
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# Factoring the zero at the origin

Dividing each of the two weights by the strip coordinate removes both
powers contributed by one site. The quotients have holomorphic values
at zero and are bounded at large imaginary parts.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Inversion

open Real

variable {z : ℂ} {l : ℝ}

def scale (z : ℂ) : ℂ := Complex.tan ((π/2 : ℝ) * z)

@[simp] theorem scale_zero : scale 0 = 0 := by simp [scale]

@[simp] theorem scale_neg (z : ℂ) : scale (-z) = -scale z := by simp [scale]

theorem scale_denom (hz : z ∈ strip) : Complex.cos ((π/2 : ℝ)*z) ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := strip_mem.mp hz
  intro h
  have hm := cos_norm ((π/2 : ℝ)*z)
  rw [h, norm_zero, zero_pow (by decide)] at hm
  have hx : 0 < cos (((π/2 : ℝ) : ℂ) * z).re := by
    apply cos_pos_of_mem_Ioo
    simp
    constructor <;> nlinarith [pi_pos]
  nlinarith [sq_nonneg (sinh (((π/2 : ℝ) : ℂ) * z).im)]

theorem scale_diff (hz : z ∈ strip) :
    HasDerivAt scale (1 / Complex.cos ((π/2 : ℝ) * z)^2 * ((π/2 : ℝ) : ℂ)) z := by
  have h := Complex.hasDerivAt_tan (scale_denom hz)
  have g : HasDerivAt (fun x : ℂ => ((π/2 : ℝ) : ℂ) * x) ((π/2 : ℝ) : ℂ) z := by
    simpa using (hasDerivAt_id' z).const_mul ((π/2 : ℝ) : ℂ)
  exact h.comp z g

theorem scale_ne (hz : z ∈ strip) (hn : z ≠ 0) : scale z ≠ 0 := by
  refine div_ne_zero ?_ (scale_denom hz)
  intro h
  have hm := sin_norm ((π/2 : ℝ)*z)
  rw [h, norm_zero, zero_pow (by decide)] at hm
  have h₁ : sin (((π/2 : ℝ) : ℂ) * z).re = 0 := by
    nlinarith [sq_nonneg (sinh (((π/2 : ℝ) : ℂ) * z).im)]
  have h₂ : sinh (((π/2 : ℝ) : ℂ) * z).im = 0 := by
    nlinarith [sq_nonneg (sin (((π/2 : ℝ) : ℂ) * z).re)]
  obtain ⟨h₃,h₄⟩ := strip_mem.mp hz
  rw [sin_eq_zero_iff_of_lt_of_lt (by simp; nlinarith [pi_pos])
    (by simp; nlinarith [pi_pos])] at h₁
  rw [sinh_eq_zero] at h₂
  have hx : ((π/2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  exact (mul_ne_zero hx hn) (Complex.ext h₁ h₂)

theorem scale_edge (hz : z.re = 1/2) : ‖scale z‖ = 1 := by
  have hd := scale_denom ((strip_mem (z := z)).mpr ⟨by linarith, hz.le⟩)
  rw [scale, Complex.tan, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hd)]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [sin_norm, cos_norm]
  have he : (((π/2 : ℝ) : ℂ)*z).re = π/4 := by simp [hz]; ring
  rw [he, sin_pi_div_four, cos_pi_div_four]

theorem scale_away (hz : z ∈ strip) (h : 1 ≤ π/2 * |z.im|) : 1/2 ≤ ‖scale z‖ := by
  let w : ℂ := ((π/2 : ℝ) : ℂ) * z
  have hw : 1 ≤ |w.im| := by
    simpa only [w, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      abs_mul, abs_of_pos (show 0 < π/2 by positivity)] using h
  have hh : 1 ≤ |sinh w.im| := by
    rw [abs_sinh]
    exact hw.trans (self_le_sinh_iff.mpr (abs_nonneg _))
  have hc : 1 ≤ sinh w.im ^ 2 := by nlinarith [sq_abs (sinh w.im)]
  rw [scale, Complex.tan, norm_div, le_div_iff₀ (norm_pos_iff.mpr (scale_denom hz))]
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, cos_norm, sin_norm]
  nlinarith [sq_nonneg (sin w.re), cos_sq_le_one w.re]


theorem zero_inside : strip ∈ 𝓝 (0:ℂ) := by
  exact (Complex.continuous_re.abs.continuousAt.preimage_mem_nhds
    (Iic_mem_nhds (by simp : |(0:ℂ).re| < 1/2)))

theorem scale_slope_ne (hz : z ∈ strip) : dslope scale 0 z ≠ 0 := by
  by_cases hn : z = 0
  · subst z
    rw [dslope_same, (scale_diff hz).deriv]
    simp [pi_pos.ne']
  · rw [dslope_of_ne _ hn, slope_def_field, scale_zero, sub_zero, sub_zero]
    exact div_ne_zero (scale_ne hz hn) hn

def scaled (l : ℝ) (z : ℂ) : ℂ :=
  dslope (weight l) 0 z / dslope scale 0 z

theorem scaled_diff (hl : 0 ≤ l) (hl' : l < π/2) :
    DifferentiableOn ℂ (scaled l) strip := by
  unfold scaled
  exact ((Complex.differentiableOn_dslope zero_inside).mpr
    (fun _ hz => (weight_diff hl hl' hz).differentiableWithinAt)).div
    ((Complex.differentiableOn_dslope zero_inside).mpr
    (fun _ hz => (scale_diff hz).differentiableAt.differentiableWithinAt))
    (fun _ hz => scale_slope_ne hz)

theorem scaled_mul (l : ℝ) (hz : z ∈ strip) : scale z * scaled l z = weight l z := by
  have e : z * dslope scale 0 z = scale z := by
    simpa using sub_smul_dslope scale 0 z
  rw [scaled, ← e, mul_assoc, mul_div_cancel₀ _ (scale_slope_ne hz)]
  simpa [show weight l 0 = 0 by simp [weight]] using sub_smul_dslope (weight l) 0 z

theorem scaled_left (l : ℝ) (hz : z ∈ strip) : scale z * -scaled l (-z) = weight l (-z) := by
  simpa using scaled_mul l (strip_neg hz)

theorem scaled_bound (hl : 0 ≤ l) (hl' : l < π/2) (hz : z ∈ strip)
    (h : 1 ≤ π/2 * |z.im|) : ‖scaled l z‖ ≤ (cos l)⁻¹ := by
  have hc := cos_pos hl hl'
  have hn := weight_norm hl hl' hz
  rw [← scaled_mul l hz, norm_mul] at hn
  rw [← one_div, le_div_iff₀ hc]
  nlinarith [mul_le_mul_of_nonneg_right (scale_away hz h)
    (mul_nonneg hc.le (norm_nonneg (scaled l z)))]
end Quench.Potts.Inversion
end
