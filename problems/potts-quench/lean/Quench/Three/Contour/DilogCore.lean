module

public import Quench.Three.Contour.Log

/-!
# A holomorphic dilogarithm primitive

We use the sign convention with derivative log(1−z)/z. The
divided difference extends this derivative at the origin. Reflection
across one half gives a second expression with a common constant,
initially left unevaluated.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

open Set

def left := {z : ℂ | z.re < 1}
def bridge := {z : ℂ | 0 < z.re ∧ z.re < 1}

theorem left_domain : Rectangular left := by
  simpa [left] using Rectangular.interval (isOpen_Iio (a := (1:ℝ)))
    (isOpen_univ (X := ℝ)) (convex_Iio _) convex_univ

theorem bridge_domain : Rectangular bridge := by
  simpa [bridge] using Rectangular.interval (isOpen_Ioo (a := (0:ℝ)) (b := 1))
    (isOpen_univ (X := ℝ)) (convex_Ioo _ _) convex_univ

variable {z : ℂ}

theorem left_slit (h : z ∈ left) : 1-z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (.inl (by simp; exact h))

theorem left_ne (h : z ∈ left) : 1-z ≠ 0 := slitPlane_ne_zero (left_slit h)

theorem right_slit (h : 0 < z.re) : z ∈ slitPlane :=
  mem_slitPlane_iff.mpr (.inl h)

theorem right_left (h : 0 < z.re) : 1-z ∈ left := by simp [left,h]

def integrand := dslope (fun z : ℂ => log (1-z)) 0

def li (z : ℂ) := wedgeIntegral 0 z integrand

theorem integrand_diff : DifferentiableOn ℂ integrand left := by
  have h : DifferentiableOn ℂ (fun z => log (1-z)) left :=
    fun _ hz => ((differentiableAt_const _ |>.sub differentiableAt_id).clog
      (left_slit hz)).differentiableWithinAt
  exact ((h.analyticOnNhd left_domain.opens).dslope _).differentiableOn

theorem integrand_eq (h : z ≠ 0) : integrand z = log (1-z)/z := by
  rw [integrand,dslope_of_ne _ h,slope_def_field,sub_zero,sub_zero,log_one,sub_zero]

@[simp] theorem li_zero : li 0 = 0 := by simp [li,wedgeIntegral]

theorem li_deriv (h : z ∈ left) : HasDerivAt li (integrand z) z :=
  left_domain.wedge_deriv integrand_diff (by simp [left]) h

theorem li_deriv_ne (h : z ∈ left) (hne : z ≠ 0) :
    HasDerivAt li (log (1-z)/z) z := (integrand_eq hne) ▸ li_deriv h

theorem li_analytic : AnalyticOnNhd ℂ li left :=
  (show DifferentiableOn ℂ li left from fun _ hz =>
    (li_deriv hz).differentiableAt.differentiableWithinAt).analyticOnNhd left_domain.opens

def offset := 2*li (1/2) - log (1/2)^2

theorem reflection_deriv (h : z ∈ bridge) :
    HasDerivAt (fun w => li w + li (1-w) - log w * log (1-w)) 0 z := by
  have h₀ := slitPlane_ne_zero (right_slit h.1)
  have h₁ := left_ne (show z ∈ left from h.2)
  have hf := (hasDerivAt_id' z).const_sub (1:ℂ)
  have hm := li_deriv_ne (right_left h.1) h₁
  rw [sub_sub_cancel] at hm
  have h₂ := HasDerivAt.comp z hm hf
  have h₃ := (hasDerivAt_log (right_slit h.1)).mul (hf.clog (left_slit h.2))
  convert ((li_deriv_ne h.2 h₀).add h₂).sub h₃ using 1
  · rfl
  field_simp
  ring

theorem reflection (h : z ∈ bridge) :
    li z + li (1-z) = log z * log (1-z) + offset := by
  have he := bridge_domain.opens.is_const_of_deriv_eq_zero bridge_domain.convex.isPreconnected
    (fun _ hv => (reflection_deriv hv).differentiableAt.differentiableWithinAt)
    (fun _ hv => (reflection_deriv hv).deriv) h (show (1/2:ℂ) ∈ bridge by norm_num [bridge])
  rw [show (1:ℂ)-1/2 = 1/2 by ring] at he
  unfold offset
  linear_combination he

end Quench.Potts.Contour
end
