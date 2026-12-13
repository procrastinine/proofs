module

public import Quench.Rapidities.Staircase

/-!
# Exact finite-volume correction to the bare rapidity sum
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

theorem count_integrable (u : Fin n → ℝ) :
    Integrable (fun x => deriv density x * count u x) :=
  density_slope_integrable.mul_bdd (count_measurable u).aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_eq_abs];exact count_bound u x)

theorem count_integral (u : Fin n → ℝ) :
    (∫ x, deriv density x * count u x) = -∑ j, density (u j) := by
  let f := fun j : Fin n => (Ici (u j)).indicator (deriv density)
  have hf (j : Fin n) : Integrable (f j) :=
    density_slope_integrable.indicator measurableSet_Ici
  have he (x : ℝ) : deriv density x * count u x =
      (∑ j, f j x) - deriv density x * ((n:ℝ)/2) := by
    rw [count,mul_sub,Finset.mul_sum]
    exact congrArg (· - _) (sum_congr rfl fun j _ => by
      by_cases h : u j ≤ x <;> simp [f,h])
  have hi (j : Fin n) : (∫ x, f j x) = -density (u j) := by
    rw [show f j = (Ici (u j)).indicator (deriv density) by rfl,
      integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => (density_deriv x).differentiableAt.hasDerivAt)
        density_slope_integrable.integrableOn density_top,zero_sub]
  simp_rw [he]
  rw [integral_sub (integrable_finsetSum _ (fun i _ => hf i))
    (density_slope_integrable.mul_const _),integral_mul_const,slope_mass,zero_mul,sub_zero,
    integral_finsetSum _ (fun i _ => hf i)]
  simp_rw [hi,Finset.sum_neg_distrib]

namespace CriticalKernel
variable (g : CriticalKernel ξ K R m) (h : Filled ξ K R u z c)

include g

theorem thermal_integrable : Integrable (fun x => ξ x * density x) :=
  g.xi.mul_bdd density_continuous.aestronglyMeasurable (.of_forall density_norm)

include h

theorem phase_integrable : Integrable (deriv z) := by
  have he (x : ℝ) := (h.phase x).deriv
  rw [funext he]
  exact (g.xi.const_mul _).sub
    (integrable_finsetSum _ fun i _ => g.scattering.comp_sub_right (u i))

theorem phase_integral :
    (∫ x, density x * deriv z x) =
      2*(n:ℝ)*(∫ x, ξ x * density x) - ∑ j, (ξ (u j) - density (u j)) := by
  let f (j : Fin n) (x : ℝ) := K (u j-x)*density x
  have hf (i : Fin n) : Integrable (f i) :=
    (g.scattering.comp_sub_left _).mul_bdd density_continuous.aestronglyMeasurable
      (.of_forall density_norm)
  have he (x : ℝ) : density x * deriv z x =
      2*(n:ℝ)*(ξ x*density x) - ∑ j, f j x := by
    rw [(h.phase x).deriv,mul_comm,sub_mul,mul_assoc,Finset.sum_mul]
    refine congrArg (_ - ·) (sum_congr rfl fun i _ => ?_)
    exact congrArg (· * density x) (by simpa only [neg_sub] using g.evenK (u i-x))
  simp_rw [he]
  rw [integral_sub (g.thermal_integrable.const_mul _) (integrable_finsetSum _ (fun i _ => hf i)),
    integral_const_mul,integral_finsetSum _ (fun i _ => hf i)]
  refine congrArg (_ - ·) (sum_congr rfl fun i _ => ?_)
  exact eq_sub_of_add_eq' (g.dressed (u i))

theorem phase_parts (hc : |c| ≤ 1/2) :
    (∫ x, deriv density x * z x) = -(∫ x, density x * deriv z x) := by
  have hd (x : ℝ) := ((density_deriv x).differentiableAt.hasDerivAt).mul (h.diff x).hasDerivAt
  have hi := density_slope_integrable.mul_bdd h.diff.continuous.aestronglyMeasurable
    (.of_forall (h.bound_z hc))
  have hj := (g.phase_integrable h).bdd_mul density_continuous.aestronglyMeasurable
    (.of_forall density_norm)
  have hh := integral_of_hasDerivAt_of_tendsto hd (hi.add hj)
    (density_bot.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le
      (.of_forall (h.bound_z hc))))
    (density_top.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le
      (.of_forall (h.bound_z hc))))
  rw [integral_add hi hj,sub_zero] at hh
  exact eq_neg_of_add_eq_zero_left hh

/-- Test the phase directly against the derivative of the infinite-volume
density. The dressed-kernel identity evaluates the scattering sum. -/
theorem bare (hc : |c| ≤ 1/2) :
    ∑ j, ξ (u j) - 2*(n:ℝ)*(∫ x, ξ x * density x) =
      ∫ x, deriv density x * discrepancy u z x := by
  have hi := density_slope_integrable.mul_bdd h.diff.continuous.aestronglyMeasurable
    (.of_forall (h.bound_z hc))
  simp only [discrepancy,mul_sub]
  rw [integral_sub hi (count_integrable u),g.phase_parts h hc,count_integral,
    g.phase_integral h,Finset.sum_sub_distrib]
  ring

end CriticalKernel

end Quench.Bethe
end
