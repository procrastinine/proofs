import Kpz.ThermalPressure.CutAverage
import Kpz.Profile.ScatterClassicalLimit

/-!
# The classical profile as a quadratic function of the charge

The classical cost of a sample is quadratic in the charge, so the profile of
a charge is its variance times the profile of the normalized charge.
-/

noncomputable section

open Matrix MeasureTheory Kpz.CurrentBound Filter
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open scoped Topology

namespace Kpz.ThermalPressure

section Plane
variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ} [NeZero d]

omit [Fintype α] [DecidableEq α] [NeZero d] in
lemma charge_scale (s : α → RowLabel) (q : Matrix (Fin d) (Fin d) ℂ) (r : ℝ) (L : List α)
    (p : α → Plane (Fin d)) :
    Scatter.charge s ((r:ℂ) • q) L p = r * Scatter.charge s q L p := by
  unfold Scatter.charge
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun k _ => ?_)
  rw [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  ring

lemma planeCost_scale (a : α → ℕ) (q : Matrix (Fin d) (Fin d) ℂ) (r : ℝ) (L M : List α)
    (s : α → RowLabel) : planeCost a ((r:ℂ) • q) L M s = r^2 * planeCost a q L M s := by
  unfold planeCost
  split
  · unfold classicalCost
    simp only [charge_scale]
    rw [← mul_div_assoc,← integral_const_mul]
    congr 2
    funext p
    ring
  · ring

end Plane

variable {d : ℕ} [NeZero d] [NeZero (d-1)] {B : ℝ}

lemma profile_scale (q : Matrix (Fin d) (Fin d) ℂ) (r : ℝ) (C : Cutoff) (hb : 1 ≤ B) (ε x t : ℝ) :
    Cell.profile ((r:ℂ) • q) C hb ε x t = r^2 * Cell.profile q C hb ε x t := by
  unfold Cell.profile
  split
  · simp only [classicalSample,planeCost_scale]
    rw [integral_const_mul]
  · ring

/-- The profile of a charge is its variance times the profile of the normalized charge. -/
theorem profile_normalized {q : Matrix (Fin d) (Fin d) ℂ} (hq : qᴴ = q) (h₀ : q ≠ 0) (C : Cutoff)
    (hb : 1 ≤ B) (ε x t : ℝ) :
    Cell.profile q C hb ε x t = chi q * Cell.profile (Cut.normalizedProbe q) C hb ε x t := by
  have hc := chi_pos hq h₀
  have hs : (Real.sqrt (chi q)) ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  have h : Cut.normalizedProbe q = (((Real.sqrt (chi q))⁻¹ : ℝ):ℂ) • q := by
    unfold Cut.normalizedProbe; rw [Complex.ofReal_inv]
  rw [h,profile_scale,inv_pow,Real.sq_sqrt hc.le,← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]

end Kpz.ThermalPressure
