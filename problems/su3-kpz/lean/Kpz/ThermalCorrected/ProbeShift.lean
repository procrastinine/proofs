import Kpz.ThermalTransport.TimeProbe

/-!
# Translating a time integral

A time average can be used to measure a current in a finite interval.
When the time doubles, the change in its pairing with a transported
spin is an inner product of two integrated currents.
-/

noncomputable section
open MeasureTheory Filter Set Kpz.ThermalCurrent
open scoped Topology InnerProductSpace ENNReal

namespace Kpz.ThermalTransport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : ℝ → H →L[ℂ] H} {P : Set ℝ → H →L[ℂ] H}

namespace timeSum

variable (hv : Inputs.UGroup V)
include hv

theorem translate (t u : ℝ) (x : H) :
    V u (timeSum V t x) = timeSum V (u+t) x - timeSum V u x := by
  rw [timeSum,← (V u).intervalIntegral_comp_comm ((hv.cont x).intervalIntegrable _ _)]
  simp only [← mul_apply_eq_comp,← hv.add]
  rw [intervalIntegral.integral_comp_add_left (fun r => V r x) u,add_zero]
  unfold timeSum
  rw [eq_sub_iff_add_eq,add_comm,intervalIntegral.integral_add_adjacent_intervals
    ((hv.cont x).intervalIntegrable _ _) ((hv.cont x).intervalIntegrable _ _)]

theorem derivative (T : ℝ) (x : H) :
    ∀ t, HasDerivAt (fun u => V u (timeSum V T x)) (V t (V T x - x)) t := by
  intro t
  simp_rw [translate hv, map_sub,← mul_apply_eq_comp,← hv.add]
  have hd (u : ℝ) : HasDerivAt (fun w => timeSum V w x) (V u x) u :=
    intervalIntegral.integral_hasDerivAt_right ((hv.cont x).intervalIntegrable _ _)
      ((hv.cont x).stronglyMeasurableAtFilter _ _) (hv.cont x).continuousAt
  simpa only [Function.comp_def,one_smul,Pi.sub_def] using!
    ((hd (t+T)).scomp t ((hasDerivAt_id' t).add_const T)).sub (hd t)

theorem paired {b y : H} (hy : ∀ t, HasDerivAt (fun u => V u b) (V t y) t)
    (x : H) (t : ℝ) :
    2 * ⟪timeSum V t x,b⟫_ℂ - ⟪timeSum V (2*t) x,b⟫_ℂ =
      ⟪V t (timeSum V t x),timeSum V t y⟫_ℂ := by
  have he : timeSum V t y = V t b - b := by
    rw [timeSum,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hy t) ((hv.cont y).intervalIntegrable _ _),hv.zero,one_apply_eq_self]
  rw [he,inner_sub_right,hv.inner_map,translate hv,inner_sub_left,two_mul,two_mul]
  abel

end timeSum

end Kpz.ThermalTransport
