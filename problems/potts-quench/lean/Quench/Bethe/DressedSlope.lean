module

public import Quench.Bethe.DressedCount

/-!
# The exact dressed derivative before locating the roots
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe

open MeasureTheory Set Real
open scoped ComplexConjugate


variable {ξ K P : ℝ → ℝ} {n : ℕ} {C : ℝ}

theorem smoothing_size (hp : Integrable P) (x : ℝ) :
    ‖smoothing P x‖ ≤ 1/2 * ∫ y, ‖P y‖ := by
  unfold smoothing
  rw [← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (smoothing_row hp x).norm (hp.norm.const_mul _)
      fun y => norm_product (density_norm _) le_rfl)

namespace Dressing

theorem smooth_against (h : Dressing ξ K P) {g : ℝ → ℝ} (hg : Integrable g) (x : ℝ) :
    Integrable (fun y => smoothing P (x-y) * g y) :=
  hg.bdd_mul (((smoothing_diff h.auxiliary.integral).continuous.comp
    (continuous_const.sub continuous_id')).aestronglyMeasurable)
    (.of_forall fun y => smoothing_size h.auxiliary.integral (x-y))

theorem shifted_resolvent (h : Dressing ξ K P) (x u : ℝ) :
    (∫ y, smoothing P (x-y)*K (y-u)) = K (x-u) - smoothing P (x-u) := by
  rw [← integral_add_right_eq_self (fun y => smoothing P (x-y)*K (y-u)) u]
  simp only [add_sub_cancel_right, show ∀ y, x-(y+u) = x-u-y by intro; ring]
  exact eq_sub_of_add_eq' (h.resolvent_eq _)

theorem test_phase (h : Dressing ξ K P) (u : Fin n → ℝ) (x : ℝ) :
    (∫ y, smoothing P (x-y) * (2*(n:ℝ)*ξ y - ∑ j, K (y-u j))) =
      2*n*(ξ x - density x) - ∑ j, (K (x-u j) - smoothing P (x-u j)) := by
  have hp := h.smooth_against h.bare.integral x
  have hs (j : Fin n) := h.smooth_against (h.scattering.integral.comp_sub_right (u j)) x
  have ht (y : ℝ) : smoothing P (x-y) * (2*n*ξ y - ∑ j, K (y-u j)) =
       2*n*(smoothing P (x-y)*ξ y) - ∑ j, smoothing P (x-y)*K (y-u j) := by
    rw [mul_sub,mul_left_comm,Finset.mul_sum]
  simp_rw [ht]
  rw [integral_sub (hp.const_mul _) (integrable_finsetSum _ fun j _ => hs j),
    integral_const_mul,integral_finsetSum _ (fun j _ => hs j),eq_sub_of_add_eq' (h.bare_eq x)]
  simp_rw [h.shifted_resolvent]

/-- No Bethe equations or crossing estimates are required. This identity
applies to all positions in the finite scattering sum. -/
theorem dressed_slope (h : Dressing ξ K P) (u : Fin n → ℝ) (z : ℝ → ℝ)
    (hz : ∀ x, HasDerivAt z (2*(n:ℝ)*ξ x - ∑ j, K (x-u j)) x)
    (hb : ∀ x, |z x| ≤ C) (x : ℝ) :
    deriv z x = 2*(n:ℝ)*density x + ∫ y, deriv (smoothing P) (x-y)*discrepancy u z y := by
  have hp := h.auxiliary.integral
  have hi := (h.bare.integral.const_mul (2*n)).sub (integrable_finsetSum Finset.univ
    (fun j _ => h.scattering.integral.comp_sub_right (u j)))
  have hd := (smoothing_deriv_integrable hp).comp_sub_left x
  have hm := (show Continuous z from continuous_iff_continuousAt.mpr
    (fun y => (hz y).continuousAt)).aestronglyMeasurable (μ := volume)
  have hv : ∀ᵐ y ∂volume, ‖z y‖ ≤ C :=
    .of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y
  have hl := hd.mul_bdd hm hv
  have hr := hd.mul_bdd (count_measurable u).aestronglyMeasurable
    (.of_forall fun y => by rw [Real.norm_eq_abs]; exact count_bound u y)
  have hh := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun y => smoothing P (x-y)) (u' := fun y => -deriv (smoothing P) (x-y))
    (v := z) (v' := fun y => 2*(n:ℝ)*ξ y - ∑ j, K (y-u j))
    (fun y _ => reflected_deriv hp x y) (fun y _ => hz y) (h.smooth_against hi x)
    (hd.neg.mul_bdd hm hv) (((smoothing_integrable hp).comp_sub_left x).mul_bdd hm hv)
  simp_rw [neg_mul,integral_neg,neg_neg] at hh
  simp only [discrepancy,mul_sub]
  rw [integral_sub hl hr,dressed_count hp u,← hh,h.test_phase,(hz x).deriv,
    Finset.sum_sub_distrib]
  ring

end Dressing

end Quench.Bethe
end
