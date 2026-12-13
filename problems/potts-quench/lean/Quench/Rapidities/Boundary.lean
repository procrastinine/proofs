module

public import Quench.Rapidities.Quantitative

/-!
# The boundary term in the phase integral
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

theorem Filled.discrepancy_deriv (h : Filled ξ K R u z c) (hx : x ∉ Set.range u) :
    HasDerivAt (discrepancy u z) (deriv z x) x := by
  refine ((h.diff x).hasDerivAt.sub_const (count u x)).congr_of_eventuallyEq ?_
  exact (count_regular hx).mono fun t ht => by simp only [discrepancy,ht]

namespace CriticalKernel

variable (g : CriticalKernel ξ K R m) (h : Filled ξ K R u z c)

include g h

theorem discrepancy_top : Tendsto (discrepancy u z) atTop (𝓝 0) := by
  obtain ⟨a,ha⟩ := (Set.finite_range u).bddAbove
  exact tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := a)
    (fun _ hx => h.discrepancy_deriv fun hu => (mem_Ioi.mp hx).not_ge (ha hu))
    (g.phase_integrable h).integrableOn h.tail.integrableOn

theorem discrepancy_bot : Tendsto (discrepancy u z) atBot (𝓝 0) := by
  obtain ⟨a,ha⟩ := (Set.finite_range u).bddBelow
  exact tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := a-1)
    (fun _ hx => h.discrepancy_deriv fun hu =>
      ((mem_Iic.mp hx).trans_lt (sub_one_lt a)).not_ge (ha hu))
    (g.phase_integrable h).integrableOn h.tail.integrableOn

theorem phase_weighted : Integrable (fun x => tau x * (deriv z x * deviation u z c x)) :=
  (centred_first.integral h (g.phase_integrable h)).bdd_mul
    tau_continuous.aestronglyMeasurable (.of_forall tau_bound)

theorem remainder_weighted :
    Integrable (fun x => tau x * (remainder R (discrepancy u z) x * deviation u z c x)) :=
  (centred_first.integral h (g.remainder_integrable h)).bdd_mul
    tau_continuous.aestronglyMeasurable (.of_forall tau_bound)

theorem boundary :
    (∫ x, tau x * (deriv z x * deviation u z c x)) =
      c^2 - (∫ x, pulse x * deviation u z c x ^ 2)/2 := by
  have hc := centred_first.product_cont h tau_continuous
  have ht : Tendsto (deviation u z c) atTop (𝓝 (-c)) := by
    rw [← zero_sub c]
    exact (g.discrepancy_top h).sub_const c
  have hb : Tendsto (deviation u z c) atBot (𝓝 (-c)) := by
    rw [← zero_sub c]
    exact (g.discrepancy_bot h).sub_const c
  have hi : Integrable (fun x => pulse x * (deviation u z c x ^ 2/2)) :=
    pulse_integrable.mul_bdd (h.continuous_primitive centred_first.cont
      centred_first.jump).aestronglyMeasurable
        (.of_forall fun x => centred_first.primitive _ (h.bound x))
  have hh := piecewise_total _ hc (hi.add (g.phase_weighted h))
    (fun x => centred_first.product_deriv h (f' := pulse) (tau_deriv x))
    (tau_bot.mul ((hb.pow 2).div_const 2)) (tau_top.mul ((ht.pow 2).div_const 2))
  simp only [Pi.add_apply] at hh
  rw [integral_add hi (g.phase_weighted h)] at hh
  simp_rw [← mul_div_assoc] at hh
  rw [integral_div] at hh
  linarith

/-- A centred version of the exact bare identity, useful because the
quadratic primitive returns to the same value at every jump. -/
theorem bare_centred (hc : |c| ≤ 1/2) :
    ∑ j, ξ (u j) - 2*(n:ℝ)*(∫ x, ξ x * density x) =
      ∫ x, deriv density x * deviation u z c x := by
  have hi := density_slope_integrable.mul_bdd h.measurable_D.aestronglyMeasurable
    (.of_forall (h.bound_D hc))
  rw [g.bare h hc]
  simp only [deviation,mul_sub]
  rw [integral_sub hi (density_slope_integrable.mul_const _),integral_mul_const,slope_mass,
    zero_mul,sub_zero]

theorem correction (hc : |c| ≤ 1/2) :
    (2*(n:ℝ)) * (∑ j, ξ (u j) - 2*(n:ℝ)*(∫ x, ξ x * density x)) =
      π * ((∫ x, pulse x * deviation u z c x ^ 2)/2 - c^2 +
        (∫ x, tau x * (remainder R (discrepancy u z) x * deviation u z c x))) := by
  rw [g.bare_centred h hc,← neg_sub,← g.boundary h,neg_add_eq_sub,
    ← integral_sub (g.remainder_weighted h) (g.phase_weighted h),← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [density_slope,h.slope];ring

end CriticalKernel

end Quench.Bethe
end
