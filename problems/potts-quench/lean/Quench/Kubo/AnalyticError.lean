module

public import Quench.Kubo.AnalyticTrace

/-!
# Uniform control of difference quotients at nonzero preparation strength

Apply Schwarz's inequality to the analytic function and once more to
its divided difference, with the value at zero filled by the derivative.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Metric

variable {F : ℂ → ℂ} {R M : ℝ} {z : ℂ}

structure DiscBound (F : ℂ → ℂ) (R M : ℝ) : Prop where
  pos : 0 < R
  diff : DifferentiableOn ℂ F (ball 0 R)
  bound : ∀ z ∈ ball 0 R, ‖F z‖ ≤ M

theorem DiscBound.dslope_bound (h : DiscBound F R M) :
    DiscBound (dslope F 0) R (2*M/R) := by
  have hm : Set.MapsTo F (ball 0 R) (closedBall (F 0) (2*M)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h.bound w hw) (h.bound 0 (mem_ball_self h.pos)))
  exact ⟨h.pos,(Complex.differentiableOn_dslope (ball_mem_nhds (0:ℂ) h.pos)).mpr h.diff,
    fun _ hw => Complex.norm_dslope_le_div_of_mapsTo_ball h.diff hm hw⟩

theorem DiscBound.secant (h : DiscBound F R M) (hz : ‖z‖ < R) (hne : z ≠ 0) :
    ‖(F z - F 0)/z - deriv F 0‖ ≤ 2*(2*M/R)/R * ‖z‖ := by
  have hh := h.dslope_bound.dslope_bound.bound z (by simpa using hz)
  rw [dslope_of_ne _ hne,slope_def_field,sub_zero,dslope_same,dslope_of_ne _ hne,
    slope_def_field,sub_zero,norm_div,div_le_iff₀ (norm_pos_iff.mpr hne)] at hh
  exact hh

theorem DiscBound.real_error (h : DiscBound F R M) {f : ℝ → ℝ}
    (he : ∀ t : ℝ, (F t).re = f t) {t : ℝ} (ht : |t| < R) (hne : t ≠ 0) :
    |(f t - f 0)/t - deriv f 0| ≤ 2*(2*M/R)/R * |t| := by
  have hd := (h.diff.differentiableAt
    (isOpen_ball.mem_nhds (show (↑(0:ℝ):ℂ) ∈ ball 0 R by simpa using h.pos))).hasDerivAt
  have hr := hd.real_of_complex
  simp only [he,Complex.ofReal_zero] at hr
  have hu := (Complex.abs_re_le_norm _).trans (h.secant (z := t) (by simpa using ht)
    (by exact_mod_cast hne))
  rw [Complex.sub_re,Complex.div_ofReal_re,Complex.sub_re,he,← Complex.ofReal_zero,
    he,Complex.ofReal_zero,Complex.norm_real,Real.norm_eq_abs] at hu
  rw [hr.deriv]
  exact hu

end Quench.Potts.Kubo
end
