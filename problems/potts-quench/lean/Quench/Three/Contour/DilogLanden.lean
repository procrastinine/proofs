module

public import Quench.Three.Contour.DilogCore

/-!
# Landen's identity on a half-plane

The transform −z/(1−z) preserves the domain Re z < 1. Its
complement is the reciprocal of 1−z, giving an exact identity
between the two principal logarithms throughout the domain.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

def landenMap (z : ℂ) := -z/(1-z)

variable {z : ℂ}

theorem landen_complement (h : z ∈ left) : 1 - landenMap z = (1-z)⁻¹ := by
  rw [landenMap]
  field_simp [left_ne h]
  ring

theorem landen_left (h : z ∈ left) : landenMap z ∈ left := by
  have he : 0 < (1-landenMap z).re := by
    rw [landen_complement h,inv_re]
    exact div_pos (by simpa using (show z.re < 1 from h)) (normSq_pos.mpr (left_ne h))
  simpa [left] using he

theorem landen_map_deriv (h : z ∈ left) :
    HasDerivAt landenMap (-1/(1-z)^2) z := by
  have hd := (hasDerivAt_id' z).neg.div ((hasDerivAt_id' z).const_sub 1) (left_ne h)
  rw [Pi.neg_apply,show -1 * (1-z) - -z * -1 = -1 by ring] at hd
  exact hd

theorem landen_deriv (h : z ∈ left) :
    HasDerivAt (fun w => li w + li (landenMap w) - log (1-w)^2/2) 0 z := by
  have h₁ := li_deriv h
  have h₂ := (li_deriv (landen_left h)).comp z (landen_map_deriv h)
  have h₃ := ((((hasDerivAt_id' z).const_sub 1).clog (left_slit h)).pow 2).div_const 2
  convert (h₁.add h₂).sub h₃ using 1
  · rfl
  by_cases hz : z = 0
  · simp [hz,landenMap]
  have hy : landenMap z ≠ 0 := div_ne_zero (neg_ne_zero.mpr hz) (left_ne h)
  rw [integrand_eq hz,integrand_eq hy,landen_complement h,
    log_inv _ (slitPlane_arg_ne_pi (left_slit h)),landenMap]
  norm_num
  field_simp [left_ne h]
  ring

theorem landen (h : z ∈ left) :
    li z + li (landenMap z) = log (1-z)^2/2 := by
  have h₀ : (0:ℂ) ∈ left := by simp [left]
  have he := left_domain.opens.is_const_of_deriv_eq_zero
    left_domain.convex.isPreconnected
    (f := fun w => li w + li (landenMap w) - log (1-w)^2/2)
    (fun _ h => (landen_deriv h).differentiableAt.differentiableWithinAt)
    (fun _ h => (landen_deriv h).deriv) h h₀
  apply sub_eq_zero.mp
  simpa [show landenMap 0 = 0 by simp [landenMap]] using he

end Quench.Potts.Contour
end
