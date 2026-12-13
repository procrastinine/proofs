module

public import Quench.Potts.Analytic.CentrePick

/-!
# Propagation of a modulus deficit along the middle line
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Pick

open Real
open scoped ComplexConjugate

variable {f : ℂ → ℂ} {z : ℂ}

theorem loss_algebra {r s u v : ℝ} (hp : 0 < r) (h₁ : r ≤ s) (h₂ : 1/r ≤ s) (hv : 0 ≤ v)
    (he : r*(u+v)^2 ≤ (r+1)^2*(u*v)) : u ≤ s*v := by
  by_contra! h
  have h₃ : r*v < u := (mul_le_mul_of_nonneg_right h₁ hv).trans_lt h
  have h₄ : v < r*u := by
    have hh := (mul_le_mul_of_nonneg_right h₂ hv).trans_lt h
    rwa [one_div,inv_mul_lt_iff₀ hp] at hh
  linarith [mul_pos (sub_pos.mpr h₄) (sub_pos.mpr h₃)]

theorem centre_loss (hd : DifferentiableOn ℂ f strip) (hf : ∀ z ∈ strip, ‖f z‖ ≤ 1)
    (hz : z.re = 1/2) :
    1-‖f (1/2)‖^2 ≤ exp (π*|z.im|) * (1-‖f z‖^2) := by
  have hs : z ∈ strip := by norm_num [strip,hz]
  have h := pick (hd.comp chart_differentiable chart_maps) (fun _ h => hf _ (chart_maps h))
    (show (1:ℂ) ∈ right by simp [right]) (coordinate_right hs)
  rw [Function.comp_apply,Function.comp_apply,chart_centre,chart_coordinate hs,
    Complex.one_re,mul_one,map_one,coordinate_re,hz,show π*(1/2)=π/2 by ring,
    sin_pi_div_two,mul_one] at h
  have hp : 0 < ‖coordinate z‖ := by rw [coordinate_norm]; positivity
  have hu := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (hf _ centre_mem) (n := 2))
  have hv := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (hf _ hs) (n := 2))
  refine loss_algebra hp ?_ ?_ hv ?_
  · rw [coordinate_norm,exp_le_exp,← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) pi_pos.le
  · rw [coordinate_norm,exp_neg,one_div,inv_inv,exp_le_exp]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) pi_pos.le
  have hw := norm_sub_norm_le (1:ℂ) (conj (f (1/2))*f z)
  rw [norm_one,norm_mul,Complex.norm_conj] at hw
  have he : 1-‖f (1/2)‖^2+(1-‖f z‖^2) ≤ 2*‖1-conj (f (1/2))*f z‖ := by
    nlinarith [sq_nonneg (‖f (1/2)‖-‖f z‖)]
  have hi : ‖coordinate z + 1‖ ≤ ‖coordinate z‖ + 1 := by simpa using norm_add_le (coordinate z) 1
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hi 2) (mul_nonneg hu hv)))
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hu hv) he 2) hp.le]

end Quench.Potts.Pick
end
