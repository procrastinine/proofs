module

public import Quench.Three.Contour.DilogOffset

/-!
# The doubling formula in the open unit disk

For both factors 1±z the argument lies strictly between −π/2 and
π/2. Consequently the logarithm of their product is the sum of
their principal logarithms throughout the disk.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology Complex
namespace Quench.Potts.Contour

open Metric

variable {z w : ℂ}

theorem log_positive_mul (h : 0 < z.re) (h' : 0 < w.re) :
    log (z*w) = log z + log w := by
  have hz := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl h))
  have hw := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl h'))
  exact log_mul (slitPlane_ne_zero (right_slit h)) (slitPlane_ne_zero (right_slit h'))
    ⟨by linarith,by linarith⟩

theorem disk_left (h : ‖z‖ < 1) : z ∈ left := (re_le_norm _).trans_lt h

theorem disk_square (h : ‖z‖ < 1) : z^2 ∈ left :=
  disk_left (by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg z) h (by decide))

theorem log_square (h : ‖z‖ < 1) :
    log (1-z^2) = log (1-z) + log (1-(-z)) := by
  rw [show 1-z^2 = (1-z)*(1-(-z)) by ring]
  refine log_positive_mul ?_ ?_
  · simpa using (show z.re < 1 from disk_left h)
  · have he := abs_lt.mp ((abs_re_le_norm z).trans_lt h)
    simp
    linarith

theorem double_deriv (h : ‖z‖ < 1) :
    HasDerivAt (fun w => li w + li (-w) - li (w^2)/2) 0 z := by
  have h₁ := li_deriv (disk_left h)
  have h₂ := (li_deriv (disk_left (z := -z) (by simpa using h))).comp z (hasDerivAt_id' z).neg
  have h₃ := ((li_deriv (disk_square h)).comp z (h := fun w : ℂ => w^2) ((hasDerivAt_id' z).pow 2)).div_const 2
  convert (h₁.add h₂).sub h₃ using 1
  · rfl
  by_cases hz : z = 0
  · simp [hz]
  rw [integrand_eq hz,integrand_eq (neg_ne_zero.mpr hz),integrand_eq (pow_ne_zero _ hz),
    log_square h]
  norm_num
  field_simp
  ring

theorem double (h : ‖z‖ < 1) : li z + li (-z) = li (z^2)/2 := by
  have hd (x : ℂ) (hx : x ∈ ball (0:ℂ) 1) := double_deriv (mem_ball_zero_iff.mp hx)
  have he := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℂ) 1).isPreconnected
    (fun _ hx => (hd _ hx).differentiableAt.differentiableWithinAt)
    (fun _ hx => (hd _ hx).deriv) (mem_ball_zero_iff.mpr h) (mem_ball_self zero_lt_one)
  exact sub_eq_zero.mp (by simpa using he)

end Quench.Potts.Contour
end
