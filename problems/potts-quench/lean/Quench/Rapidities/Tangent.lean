module

public import Quench.Rapidities.Quantitative

/-!
# A supporting-line estimate at the point being tested
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

/-- Right-tail mass of the thermodynamic density. -/
def tail (x : ℝ) := 1/4 - cumulative x

theorem density_tail_eq (x : ℝ) : (∫ y in Ioi x, density y) = tail x := by
  rw [density_tail,tail,cumulative]
  ring

theorem slope_tail_eq (x : ℝ) : (∫ y in Ioi x, deriv density y) = -density x := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun y _ =>
    (density_deriv y).differentiableAt.hasDerivAt) density_slope_integrable.integrableOn
      density_top,zero_sub]

def tangent (x y : ℝ) := deriv density y + π*tau x*density y

theorem tangent_eq (x y : ℝ) : tangent x y = π*(tau x-tau y)*density y := by
  rw [tangent,density_slope];ring

theorem tangent_nonpos (h : x ≤ y) : tangent x y ≤ 0 := by
  rw [tangent_eq]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos pi_pos.le (sub_nonpos.mpr (tau_strict.monotone h)))
    (density_pos _).le

theorem tangent_nonneg (h : y ≤ x) : 0 ≤ tangent x y := by
  rw [tangent_eq]
  exact mul_nonneg (mul_nonneg pi_pos.le (sub_nonneg.mpr (tau_strict.monotone h)))
    (density_pos _).le

theorem tangent_integrable (x : ℝ) : Integrable (tangent x) :=
  density_slope_integrable.add (density_integrable.const_mul _)

theorem tangent_tail (x : ℝ) :
    (∫ y in Ioi x, tangent x y) = -density x + π*tau x*tail x := by
  unfold tangent
  rw [integral_add density_slope_integrable.integrableOn
    (density_integrable.const_mul _).integrableOn,integral_const_mul,slope_tail_eq,density_tail_eq]

theorem tangent_margin (x : ℝ) : 0 ≤ density x - π*tau x*tail x := by
  have he : (∫ y in Ioi x, tangent x y) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact tangent_nonpos (mem_Ioi.mp hy).le
  rw [tangent_tail] at he
  linarith

theorem row_norm {H : ℝ → ℝ} (h : ∀ y, H y ∈ Set.Icc (0:ℝ) 1) (y : ℝ) : ‖H y‖ ≤ 1 := by
  rw [norm_of_nonneg (h y).1];exact (h y).2

theorem tangent_bound {H : ℝ → ℝ} (hm : Measurable H) (hh : ∀ y, H y ∈ Set.Icc (0:ℝ) 1)
    (x : ℝ) :
    -density x + π*tau x*tail x ≤
      (∫ y, deriv density y * H y) + π*tau x*(∫ y, density y * H y) := by
  have hi := density_slope_integrable.mul_bdd hm.aestronglyMeasurable (.of_forall (row_norm hh))
  have hj := density_integrable.mul_bdd hm.aestronglyMeasurable (.of_forall (row_norm hh))
  rw [← tangent_tail,← integral_indicator measurableSet_Ioi,← integral_const_mul,
    ← integral_add hi (hj.const_mul _)]
  refine integral_mono ((tangent_integrable _).indicator measurableSet_Ioi)
    (hi.add (hj.const_mul _)) ?_
  intro y
  change (Ioi x).indicator (tangent x) y ≤
    deriv density y * H y + π*tau x*(density y * H y)
  rw [← mul_assoc,← add_mul,← tangent]
  by_cases hy : x < y
  · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hy)]
    exact le_mul_of_le_one_right (tangent_nonpos hy.le) (hh y).2
  rw [Set.indicator_of_notMem (show y ∉ Ioi x from hy)]
  exact mul_nonneg (tangent_nonneg (le_of_not_gt hy)) (hh y).1

/-- At a crossing it suffices to use the tail cut at `x` itself.
This avoids inverting the tail distribution near the last rapidity. -/
theorem slope_right {H : ℝ → ℝ} {L : ℝ} (hL : 1 < L) (hx : 0 ≤ x)
    (hm : Measurable H) (hh : ∀ y, H y ∈ Set.Icc (0:ℝ) 1)
    (he : (∫ y, density y * H y) < L * tail x) :
    0 < L * density x + (∫ y, deriv density y * H y) := by
  have hb := tangent_bound hm hh x
  have hz : tau 0 = 0 := by simp [tau]
  rcases hx.eq_or_lt with h|h
  · rw [← h,hz] at hb
    rw [← h]
    nlinarith [density_pos 0]
  have hp : 0 < π*tau x := mul_pos pi_pos (hz ▸ tau_strict h)
  linarith [mul_nonneg (sub_nonneg.mpr hL.le) (tangent_margin x),mul_lt_mul_of_pos_left he hp]

end Quench.Bethe
end
